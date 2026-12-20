import TorsionDefs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.Coset.Card

/-!
# Finite duality over the rational circle

We keep track of the standard character of each cyclic summand. Restriction
to a subgroup is onto by divisibility of the rational circle.
-/

namespace TorsionRealization

noncomputable section
open Function

/-- Reduction of rational values modulo the integers. -/
def qz : ℚ →+ QZ := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

theorem qz_zero_iff (r : ℚ) : qz r = 0 ↔ ∃ m : ℤ, (m : ℚ) = r := by
  change (r : AddCircle (1 : ℚ)) = 0 ↔ _
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]

@[simp] theorem qz_int (m : ℤ) : qz m = 0 := (qz_zero_iff _).2 ⟨m, rfl⟩

theorem qz_surjective : Surjective qz :=
  QuotientAddGroup.mk'_surjective _

/-- The character taking a cyclic generator to `1/n`. -/
def zchar (n : ℕ) : ZMod n →+ QZ :=
  ZMod.lift n ⟨zmultiplesHom _ (qz (1 / (n : ℚ))), by
    rw [zmultiplesHom_apply, ← map_zsmul, zsmul_eq_mul, Int.cast_natCast]
    by_cases h : n = 0
    · simp [h]
    · rw [mul_one_div, div_self (Nat.cast_ne_zero.mpr h)]
      exact_mod_cast qz_int 1⟩

@[simp] theorem zchar_int (n : ℕ) (a : ℤ) : zchar n a = qz (a / (n : ℚ)) := by
  simp [zchar, ← map_zsmul, zsmul_eq_mul, div_eq_mul_inv]

@[simp] theorem zchar_one (n : ℕ) : zchar n 1 = qz (1 / (n : ℚ)) := by
  simpa using zchar_int n 1

theorem zchar_injective {n : ℕ} (hn : 0 < n) : Injective (zchar n) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [zchar_int, qz_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rintro ⟨m, hm⟩
  have h := (eq_div_iff (Nat.cast_ne_zero.mpr hn.ne')).1 hm
  refine ⟨m, ?_⟩
  rw [mul_comm]
  exact_mod_cast h.symm

/-- The usual symmetric perfect form on a cyclic group. -/
def zform (n : ℕ) : ZMod n →+ ZMod n →+ QZ :=
  AddMonoidHom.compHom (zchar n) |>.comp AddMonoidHom.mul

theorem zform_apply (n : ℕ) (x y : ZMod n) : zform n x y = zchar n (x * y) := rfl

/-- The pairing `(x,y) ↦ xy/n` identifies a finite cyclic group with its dual. -/
theorem zform_bijective {n : ℕ} (hn : 0 < n) : Bijective (zform n) := by
  constructor
  · intro x y h
    apply zchar_injective hn
    simpa [zform_apply] using DFunLike.congr_fun h (1 : ZMod n)
  · intro f
    have hf : n • f 1 = 0 := by rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hn).1 hf
    have h1 : zform n (m : ZMod n) 1 = f 1 := by
      rw [zform_apply, mul_one, ← hm, mul_one]
      simpa using zchar_int n (m : ℤ)
    refine ⟨m, AddMonoidHom.ext fun a => ?_⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    rw [← mul_one (a : ZMod n), ← zsmul_eq_mul, map_zsmul, h1, map_zsmul]

variable (G : Type*) [AddCommGroup G]

/-- Coordinates for an arbitrary finite abelian group, omitting trivial factors. -/
theorem cyclic_coordinates [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ), (∀ i, 1 < d i) ∧
      Nonempty (G ≃+ ((i : ι) → ZMod (d i))) := by
  obtain ⟨ι, hι, d, hd, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  exact ⟨ι, hι, d, hd, ⟨e.trans (DirectSum.addEquivProd _)⟩⟩

/-- A finite abelian group is noncanonically isomorphic to its rational-circle dual. -/
theorem dual_equiv [Finite G] : Nonempty ((G →+ QZ) ≃+ G) := by
  classical
  obtain ⟨ι, _, d, hd, ⟨e⟩⟩ := cyclic_coordinates G
  let h i := (AddEquiv.ofBijective (zform (d i))
    (zform_bijective (Nat.zero_lt_of_lt (hd i)))).symm
  exact ⟨e.addMonoidHomCongrLeft.trans <|
    (Pi.addMonoidHomAddEquiv (fun i => ZMod (d i)) QZ).trans <|
      (AddEquiv.piCongrRight h).trans e.symm⟩

theorem dual_card [Finite G] : Nat.card (G →+ QZ) = Nat.card G :=
  Nat.card_congr (dual_equiv G).some.toEquiv

variable {G}

/-- Separation by characters. -/
theorem eq_zero_of_dual [Finite G] {x : G} (h : ∀ f : G →+ QZ, f x = 0) : x = 0 := by
  obtain ⟨ι, _, d, hd, ⟨e⟩⟩ := cyclic_coordinates G
  apply e.injective
  rw [map_zero]
  funext i
  apply zchar_injective (Nat.zero_lt_of_lt (hd i))
  rw [Pi.zero_apply, map_zero]
  exact h ((zchar (d i)).comp ((Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom))

/-- Nondegeneracy suffices to prove perfection on finite groups. -/
theorem perfect_of_injective [Finite G] {b : G →+ G →+ QZ} (h : Injective b) : Bijective b := by
  obtain ⟨e⟩ := dual_equiv G
  refine ⟨h, fun f => ?_⟩
  obtain ⟨x, hx⟩ := (Finite.injective_iff_bijective.mp (e.injective.comp h)).2 (e f)
  exact ⟨x, e.injective hx⟩

/-- Restriction of a perfect form to its second argument in a subgroup. -/
def restrict (b : G →+ G →+ QZ) (H : AddSubgroup G) : G →+ H →+ QZ :=
  (AddMonoidHom.compHom.flip H.subtype).comp b

@[simp] theorem restrict_apply (b : G →+ G →+ QZ) (H : AddSubgroup G) (x : G) (y : H) :
    restrict b H x y = b x y := rfl

theorem restrict_surjective {b : G →+ G →+ QZ} (hb : Surjective b) (H : AddSubgroup G) :
    Surjective (restrict b H) := by
  intro f
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible QZ).extension_property_addMonoidHom
    H.subtype H.subtype_injective f
  obtain ⟨x, rfl⟩ := hb g
  exact ⟨x, hg⟩

namespace Marked

variable (X : Marked G)

theorem isotropic (x y : X.H) : X.form x y = 0 := (X.self_perp _).1 x.2 y

theorem restrict_ker : (restrict X.form X.H).ker = X.H := by
  ext x
  rw [X.self_perp, AddMonoidHom.mem_ker]
  exact DFunLike.ext_iff

theorem restrict_onto : Surjective (restrict X.form X.H) :=
  restrict_surjective X.perfect.2 _

/-- The quotient by the marked subgroup is the dual of the marked subgroup. -/
def quotientDual : G ⧸ X.H ≃+ (X.H →+ QZ) :=
  (QuotientAddGroup.quotientAddEquivOfEq X.restrict_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ X.restrict_onto)

theorem card [Finite G] : Nat.card G = Nat.card X.H ^ 2 := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup X.H,
    Nat.card_congr X.quotientDual.toEquiv, dual_card, sq]

end Marked

end
end TorsionRealization
