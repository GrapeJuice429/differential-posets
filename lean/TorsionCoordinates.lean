import TorsionPairing
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Cyclic coordinates and lifts of the dual generators

A coordinate system on the marked subgroup and lifts of its standard dual
generators determine the form on a common generating group. Agreement on
the matrix of lift pairings then gives a marked isometry inducing the given
identification of the subgroups.
-/

namespace TorsionRealization
noncomputable section
open Function

variable {ι G G' : Type*} [AddCommGroup G] [AddCommGroup G']

/-- A product of cyclic groups, written in the vertex-label coordinates. -/
abbrev CyclicProd (d : ι → ℕ) := (i : ι) → ZMod (d i)

/-- The integer linear combination of a family of generators. -/
def linComb [Fintype ι] (y : ι → G) : (ι → ℤ) →+ G where
  toFun z := ∑ i, z i • y i
  map_zero' := by simp
  map_add' x z := by simp [add_smul, Finset.sum_add_distrib]

theorem linComb_apply [Fintype ι] (y : ι → G) (z : ι → ℤ) :
    linComb y z = ∑ i, z i • y i := rfl

@[simp] theorem linComb_single [Fintype ι] [DecidableEq ι] (y : ι → G) (i : ι) :
    linComb y (Pi.single i 1) = y i := by
  simp [linComb_apply, Pi.single_apply]

/-- Every rational-circle value killed by `n` has an integer numerator
with denominator `n`. -/
theorem qz_numerator {n : ℕ} {a : QZ} (hn : 0 < n) (ha : n • a = 0) :
    ∃ m : ℤ, qz (m / (n : ℚ)) = a := by
  obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hn).1 ha
  rw [mul_one] at hm
  exact ⟨m, by rw [Int.cast_natCast]; exact hm⟩

/-- The standard characters generate the entire dual of a product. -/
theorem character_expansion [Fintype ι] {d : ι → ℕ} (hd : ∀ i, 1 < d i)
    (χ : CyclicProd d →+ QZ) :
    ∃ z : ι → ℤ, ∀ t : CyclicProd d, χ t = ∑ i, z i • zchar (d i) (t i) := by
  classical
  let u (i : ι) : CyclicProd d := Pi.single i 1
  have hu (i : ι) : d i • χ (u i) = 0 := by
    rw [← map_nsmul]
    unfold u
    rw [← Pi.single_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.single_zero, map_zero]
  choose z hz using fun i => qz_numerator (Nat.zero_lt_of_lt (hd i)) (hu i)
  have hz' (i : ι) : z i • zchar (d i) 1 = χ (u i) := by
    rw [zchar_one, ← map_zsmul, zsmul_eq_mul, mul_one_div, hz]
  refine ⟨z, fun t => ?_⟩
  calc
    χ t = χ (∑ i, Pi.single i (t i)) := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (t i)
      have he : t i = a • (1 : ZMod (d i)) := by rw [zsmul_eq_mul, mul_one, ha]
      rw [he, Pi.single_zsmul, map_zsmul, map_zsmul, smul_comm (z i) a, hz']

/-- The cyclic decomposition of the marked subgroup and a lift of each
coordinate character, as in (5). -/
structure Lifts (X : Marked G) (d : ι → ℕ) where
  coords : X.H ≃+ CyclicProd d
  y : ι → G
  test : ∀ i (h : X.H), X.form (y i) h = zchar (d i) (coords h i)

namespace Lifts

variable {X : Marked G} {Y : Marked G'} {d : ι → ℕ}

theorem exists_coords (e : X.H ≃+ CyclicProd d) :
    ∃ P : Lifts X d, P.coords = e := by
  let χ (i : ι) := (zchar (d i)).comp
    ((Pi.evalAddMonoidHom (fun j => ZMod (d j)) i).comp e.toAddMonoidHom)
  choose y hy using fun i => X.restrict_onto (χ i)
  exact ⟨⟨e, y, fun i h => DFunLike.congr_fun (hy i) h⟩, rfl⟩

variable (P : Lifts X d)

/-- Integral generators in the chosen coordinates. -/
def E : CyclicProd d →+ G := X.H.subtype.comp P.coords.symm.toAddMonoidHom

theorem E_injective : Injective P.E := X.H.subtype_injective.comp P.coords.symm.injective

@[simp] theorem E_mem (t : CyclicProd d) : P.E t ∈ X.H := (P.coords.symm t).2

@[simp] theorem E_coords (h : X.H) : P.E (P.coords h) = h := by
  change (P.coords.symm (P.coords h) : G) = h
  rw [P.coords.symm_apply_apply]

@[simp] theorem test_E (i : ι) (t : CyclicProd d) :
    X.form (P.y i) (P.E t) = zchar (d i) (t i) := by
  change X.form (P.y i) (P.coords.symm t) = _
  rw [P.test, P.coords.apply_symm_apply]

@[simp] theorem E_test (t : CyclicProd d) (i : ι) :
    X.form (P.E t) (P.y i) = zchar (d i) (t i) := by
  rw [X.symm, P.test_E]

@[simp] theorem E_E (t u : CyclicProd d) : X.form (P.E t) (P.E u) = 0 :=
  X.isotropic (P.coords.symm t) (P.coords.symm u)

theorem mem_iff (x : G) : x ∈ X.H ↔ ∀ t, X.form x (P.E t) = 0 := by
  rw [X.self_perp]
  constructor
  · exact fun h t => h (P.coords.symm t)
  · intro h y
    simpa using h (P.coords y)

theorem multiple_mem (i : ι) : d i • P.y i ∈ X.H := by
  rw [X.self_perp]
  intro h
  rw [map_nsmul, AddMonoidHom.nsmul_apply, P.test, ← map_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, map_zero]

theorem pairing_killed (i j : ι) : (d i * d j) • X.form (P.y i) (P.y j) = 0 := by
  rw [mul_smul, ← map_nsmul, ← AddMonoidHom.nsmul_apply, ← map_nsmul]
  exact X.isotropic ⟨_, P.multiple_mem i⟩ ⟨_, P.multiple_mem j⟩

variable [Fintype ι]

/-- The map from the common presentation `H × ℤ^ι`. -/
def present : CyclicProd d × (ι → ℤ) →+ G := P.E.coprod (linComb P.y)

theorem present_apply (x : CyclicProd d × (ι → ℤ)) :
    P.present x = P.E x.1 + linComb P.y x.2 := rfl

@[simp] theorem present_zero (t : CyclicProd d) : P.present (t, 0) = P.E t := by
  simp [present_apply]

theorem pair_comb (a : G) (z : ι → ℤ) :
    X.form a (linComb P.y z) = ∑ i, z i • X.form a (P.y i) := by
  simp [linComb_apply]

theorem comb_pair (z : ι → ℤ) (a : G) :
    X.form (linComb P.y z) a = ∑ i, z i • X.form (P.y i) a := by
  rw [X.symm, P.pair_comb]
  exact Finset.sum_congr rfl fun _ _ => by rw [X.symm]

theorem present_surjective (hd : ∀ i, 1 < d i) : Surjective P.present := by
  intro a
  obtain ⟨z, hz⟩ := character_expansion hd ((X.form a).comp P.E)
  have hm : a - linComb P.y z ∈ X.H := by
    rw [P.mem_iff]
    intro t
    rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero, P.comb_pair]
    simp_rw [P.test_E]
    exact hz t
  refine ⟨(P.coords ⟨_, hm⟩, z), ?_⟩
  rw [present_apply, P.E_coords]
  exact sub_add_cancel _ _

/-- Evaluation of the form on arbitrary words in these generators. -/
theorem present_pair (x y : CyclicProd d × (ι → ℤ)) :
    X.form (P.present x) (P.present y) =
      (∑ i, x.2 i • zchar (d i) (y.1 i)) +
      ∑ j, y.2 j • (zchar (d j) (x.1 j) + ∑ i, x.2 i • X.form (P.y i) (P.y j)) := by
  rw [P.present_apply y, map_add, P.pair_comb, P.present_apply x, map_add]
  simp only [AddMonoidHom.add_apply, P.E_E, zero_add, P.comb_pair, P.test_E, P.E_test]

variable (Q : Lifts Y d) (h : ∀ i j, Y.form (Q.y i) (Q.y j) = X.form (P.y i) (P.y j))

include h in
theorem equal_present (x y : CyclicProd d × (ι → ℤ)) :
    Y.form (Q.present x) (Q.present y) = X.form (P.present x) (P.present y) := by
  simp only [P.present_pair, Q.present_pair, h]

include h in
theorem equal_mark (x : CyclicProd d × (ι → ℤ)) :
    Q.present x ∈ Y.H ↔ P.present x ∈ X.H := by
  rw [Q.mem_iff, P.mem_iff]
  apply forall_congr'
  intro t
  rw [← P.present_zero, ← Q.present_zero, P.equal_present Q h]

/-- Agreement of the lift pairings suffices for a marked isometry. -/
def isometry (hd : ∀ i, 1 < d i) : Isometry X Y :=
  commonIsometry X Y P.present (P.present_surjective hd) Q.present (Q.present_surjective hd)
    (P.equal_present Q h) (P.equal_mark Q h)

/-- The isometry induces exactly the given coordinate identification. -/
theorem isometry_E (hd : ∀ i, 1 < d i) (t : CyclicProd d) :
    (P.isometry Q h hd).toAddEquiv (P.E t) = Q.E t := by
  rw [← P.present_zero, isometry, commonIsometry_apply, Q.present_zero]

end Lifts
end
end TorsionRealization
