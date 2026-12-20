import CritBoundary
import Mathlib.Algebra.Polynomial.Sequence

/-!
# The falling powers over arbitrary coefficient rings

In the boundary argument the coefficient ring can be a quotient by a
prime power. A monic polynomial of each degree still gives a basis in
the presence of zero divisors. We isolate the highest nonzero coefficient
of any putative linear dependence.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {R : Type*} [Ring R]

private theorem monic_independent (f : ℕ → R[X]) (hf : ∀ n, (f n).Monic)
    (hd : ∀ n, (f n).natDegree = n) : LinearIndependent R f := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hz i hi
  by_contra hc
  let t := s.filter (fun j => c j ≠ 0)
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hc⟩⟩
  let k := t.max' ht
  obtain ⟨hk,hck⟩ := mem_filter.mp (show k ∈ t from max'_mem t ht)
  have he := congrArg (fun p : R[X] => p.coeff k) hz
  change (∑ j ∈ s, c j • f j).coeff k = (0 : R[X]).coeff k at he
  rw [finset_sum_coeff,coeff_zero,sum_eq_single_of_mem k hk] at he
  · have ht' : (f k).coeff k = 1 := by simpa only [hd] using (hf k).coeff_natDegree
    rw [coeff_smul,ht',smul_eq_mul,mul_one] at he
    exact hck he
  · intro j hj hjk
    by_cases h : c j = 0
    · simp [h]
    have hle : j ≤ k := le_max' t j (mem_filter.mpr ⟨hj,h⟩)
    rw [coeff_smul,coeff_eq_zero_of_natDegree_lt (show (f j).natDegree < k from
      (hd j).trans_lt (lt_of_le_of_ne hle hjk)),smul_zero]

/-- The base changes of the integral falling powers are a left module
basis, including over every residue ring. Set r = 1 for the ordinary
falling powers used in equation (3). -/
theorem falling_basis (R : Type*) [Ring R] (r : ℕ) :
    ∃ B : Basis ℕ R R[X], ∀ i, B i = (falling r i).map (Int.castRingHom R) := by
  let f := fun i => (falling r i).map (Int.castRingHom R)
  suffices h : LinearIndependent R f ∧ Submodule.span R (Set.range f) = ⊤ from
    ⟨Basis.mk h.1 (eq_top_iff.mp h.2), fun i => Basis.mk_apply _ _ _⟩
  rcases subsingleton_or_nontrivial R with h|h
  · exact ⟨linearIndependent_of_subsingleton, Subsingleton.elim _ _⟩
  have hm (i : ℕ) : (f i).Monic := (falling_monic r i).map _
  have hd (i : ℕ) : (f i).natDegree = i :=
    ((falling_monic r i).natDegree_map _).trans (falling_degree _ _)
  let S : Polynomial.Sequence R := ⟨f, fun i => by rw [degree_eq_natDegree (hm i).ne_zero,hd]⟩
  exact ⟨monic_independent f hm hd, S.span (fun i => by
    change IsUnit (f i).leadingCoeff
    rw [(hm i).leadingCoeff]
    exact isUnit_one)⟩

end Critical
