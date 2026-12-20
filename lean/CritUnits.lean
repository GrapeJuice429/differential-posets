import CritModBlocks
import Mathlib.Data.Multiset.Sort

/-!
# The number of units

For each residue field element, sort the gaps at roots in that residue
class in descending order. The root multiplicity selects an initial
segment. A zero relation selects all the gaps in the class. A single
prime is used in the entire sum before maximizing.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

/-- Sum of the largest `k` values on `s`, including multiplicity.
Taking past the end of the list is equivalent to padding with zeros. -/
def largest (s : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  (((s.val.map f).sort (· ≥ ·)).take k).sum

theorem list_layers {b : ℕ} (l : List ℕ) (hl : l.Pairwise (· ≥ ·))
    (hb : ∀ x ∈ l, x ≤ b) (k : ℕ) :
    (∑ a : Fin b, min k ((l.filter fun x => a.val < x).length)) = (l.take k).sum := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨hxb,hb⟩ := List.forall_mem_cons.mp hb
    cases k with
    | zero => simp
    | succ k =>
      have h : ∀ a : Fin b, min (k+1) (((x::l).filter fun y => a.val < y).length) =
          (if a.val < x then 1 else 0) + min k ((l.filter fun y => a.val < y).length) := by
        intro a
        by_cases ha : a.val < x
        · simp only [List.filter_cons, decide_eq_true_eq,ha,if_true,List.length_cons]
          omega
        · have he : (l.filter fun y => a.val < y) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro y hy
            simp only [decide_eq_true_eq]
            exact not_lt.mpr (le_trans (hx y hy) (not_lt.mp ha))
          simp [ha,he]
      simp_rw [h]
      rw [sum_add_distrib, ih hl hb, sum_boole, Nat.cast_id]
      change (prefixSet b x).card + _ = _
      rw [card_prefixSet hxb]
      rfl

theorem largest_layers {b : ℕ} (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ i ∈ s, f i ≤ b) (k : ℕ) :
    largest s f k = ∑ a : Fin b, min k (s.filter fun i => a.val < f i).card := by
  have hb : ∀ x ∈ (s.val.map f).sort (· ≥ ·), x ≤ b := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hx)
    exact hs i hi
  rw [largest,← list_layers _ (Multiset.sort_sorted _ _) hb]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change (Multiset.filter (fun x => a.val < x) (↑((s.val.map f).sort (· ≥ ·)) : Multiset ℕ)).card = _
  rw [Multiset.sort_eq,Multiset.filter_map,Multiset.card_map]
  rfl

variable {p : ℕ → ℕ} {r n ℓ b : ℕ} {Q F : ℤ[X]}

/-- The index `i` denotes the gap born at rank `i`, hence the root `r*(n-i)`. -/
def residueSet (r n : ℕ) {ℓ : ℕ} (u : ZMod ℓ) : Finset ℕ :=
  (range (n+1)).filter fun i => u = (rootAt r n i : ZMod ℓ)

/-- Multiplicity truncated at the total number of possible roots in the zero case. -/
def residueLength (n : ℕ) (Q : ℤ[X]) {ℓ : ℕ} (u : ZMod ℓ) : ℕ :=
  if reducePoly ℓ Q = 0 then n+1 else rootMultiplicity u (reducePoly ℓ Q)

/-- The number `L_ℓ` of the paper for an arbitrary relation `Q`. -/
def residueSum (p : ℕ → ℕ) (r n : ℕ) (Q : ℤ[X]) (ℓ : ℕ) [NeZero ℓ] : ℕ :=
  ∑ u : ZMod ℓ, largest (residueSet r n u) (gap p) (residueLength n Q u)

theorem level_reduction (p : ℕ → ℕ) (r n a ℓ : ℕ) :
    reducePoly ℓ (levelPoly p r n a) =
      ∏ i ∈ levels p n a, (X - C (rootAt r n i : ZMod ℓ)) := by
  simp only [levelPoly,_root_.map_prod,_root_.map_sub,reducePoly_X,reducePoly_C]

theorem residueSum_eq (p : ℕ → ℕ) (r n : ℕ) (Q : ℤ[X]) [Fact ℓ.Prime] :
    residueSum p r n Q ℓ =
      ∑ a : Fin (maxGap p n),
        (gcd (reducePoly ℓ (levelPoly p r n a.val)) (reducePoly ℓ Q)).natDegree := by
  have he : ∀ u : ZMod ℓ, ∀ i ∈ residueSet r n u, gap p i ≤ maxGap p n :=
    fun _ _ hi => gap_le_maxGap p (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1))
  unfold residueSum
  simp_rw [fun u => largest_layers _ _ (he u)]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hcard : (levels p n a.val).card ≤ n+1 :=
    (card_filter_le _ _).trans (le_of_eq (card_range _))
  rw [level_reduction,gcd_sum_roots _ _ _ _ hcard]
  apply sum_congr rfl
  intro u _
  simp only [residueLength,residueSet,levels,filter_filter,and_comm]

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M r)

theorem mod_nullity (h₀ : ranks M 0 = 1) (n : ℕ) (Q : ℤ[X]) [Fact ℓ.Prime] :
    modDim (Coker (aeval (S.W n) Q)) ℓ = residueSum (ranks M) r n Q ℓ := by
  letI : ∀ i : Fin (maxGap (ranks M) n),
      Module.Finite ℤ (Block (levelPoly (ranks M) r n i.val) Q) :=
    fun _ => block_finite_type (levelPoly_monic _ _ _ _) Q
  rw [modDim_equiv (S.blocks h₀ n Q).some ℓ,modDim_pi _ (Fact.out : ℓ.Prime),residueSum_eq]
  exact sum_congr rfl fun _ _ => block_modDim (levelPoly_monic _ _ _ _) Q

theorem critical_nullity (h₀ : ranks M 0 = 1) (n : ℕ) (F : ℤ[X]) [Fact ℓ.Prime] :
    modDim (Coker (criticalMatrix (S.W n) r n F)) ℓ =
      residueSum (ranks M) r n (centered r n F) ℓ := by
  rw [← S.mod_nullity h₀]
  have he : LinearMap.range (criticalMatrix (S.W n) r n F) =
      LinearMap.range (aeval (S.W n) (centered r n F)) := by
    rw [criticalMatrix_eq,LinearMap.range_neg]
  exact modDim_equiv (Submodule.quotEquivOfEq _ _ he) _

/-- The modular dimension of the finite critical group, with the free factor removed. -/
theorem critical_mod_dimension (h₀ : ranks M 0 = 1) (h : TopValue r n F) [Fact ℓ.Prime] :
    modDim (Submodule.torsion ℤ (Coker (criticalMatrix (S.W n) r n F))) ℓ =
      residueSum (ranks M) r n (centered r n F) ℓ - 1 := by
  letI := criticalBlocks_finite h₀ h
  letI : Module.Finite ℤ (criticalBlocks (ranks M) r n F) := Module.Finite.of_finite
  have hp : ℓ.Prime := Fact.out
  rw [← S.critical_nullity h₀,modDim_equiv (S.full_critical h₀ n F).some ℓ,
    modDim_prod hp,modDim_int hp,modDim_equiv (S.critical h₀ h).some ℓ,Nat.add_sub_cancel_left]

/-- Smith unit count of the full matrix. The maximum is achieved. -/
theorem critical_max (h₀ : ranks M 0 = 1) {s : Fin b → ℕ}
    (hs : Smith (criticalMatrix (S.W n) r n F) s) :
    IsGreatest {k : ℕ | ∃ ℓ : ℕ, ∃ _ : Fact ℓ.Prime,
      residueSum (ranks M) r n (centered r n F) ℓ = k} (ranks M n - unitCount s) := by
  have hr : ranks M n = b := hs.diagonal.rank
  rw [hr]
  convert hs.units using 1
  ext x
  constructor
  · rintro ⟨ℓ,hℓ,rfl⟩
    exact ⟨ℓ,hℓ.out,S.critical_nullity h₀ n F⟩
  · rintro ⟨ℓ,hℓ,rfl⟩
    letI : Fact ℓ.Prime := ⟨hℓ⟩
    exact ⟨ℓ,this,(S.critical_nullity h₀ n F).symm⟩

theorem critical_units (h₀ : ranks M 0 = 1) {s : Fin b → ℕ}
    (hs : Smith (criticalMatrix (S.W n) r n F) s) :
    unitCount s = ranks M n - sSup {k : ℕ | ∃ ℓ : ℕ, ∃ _ : Fact ℓ.Prime,
      residueSum (ranks M) r n (centered r n F) ℓ = k} := by
  have hr : ranks M n = b := hs.diagonal.rank
  rw [(S.critical_max h₀ hs).csSup_eq,hr,Nat.sub_sub_self (unitCount_le _)]

end System
end Critical
