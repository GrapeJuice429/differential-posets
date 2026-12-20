import BlocksEdges

/-! # Weighted incidence sums on the complete-graph prefix -/
namespace TorsionRealization.Wiring
open Finset Graph
open scoped Classical
noncomputable section
variable {P A : Type} [Fintype P] [Fintype A]

lemma weighted (f : P → Prop) (z : ℤ) :
    (∑ p, if f p then z else 0) = (hits f : ℤ) * z := by
  unfold hits
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : f p <;> simp [h]

lemma by_value (a : P → A) (F : A → ℤ) :
    (∑ p, F (a p)) = ∑ x, (hits (fun p => a p = x) : ℤ) * F x := by
  calc
    _ = ∑ p, ∑ x, @ite ℤ (a p = x) (Classical.propDecidable _) (F x) 0 := by
      refine sum_congr rfl fun p _ => ?_
      exact (Fintype.sum_ite_eq (a p) F).symm
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun x _ => weighted _ _

lemma uniform [Zero A] (a : P → A) (F : A → ℤ) (hf : F 0 = 0) (t : ℕ)
    (h : ∀ x, x ≠ 0 → hits (fun p => a p = x) = t) :
    (∑ p, F (a p)) = (t : ℤ) * ∑ x, F x := by
  rw [by_value a F,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx,hf]
  rw [h _ hx]

lemma both_ends (f : Line P → ℤ) (ht : ∀ p, f (tip p) = 0)
    (hl : ∀ p, f (edge p p) = 0) : (∑ p : P, ∑ l ∈ fan p, f l) = 2 * ∑ l, f l := by
  have each (p : P) : (∑ l ∈ fan p, f l) =
      ∑ l : Line P, @ite ℤ (l ∈ fan p) (Classical.propDecidable _) (f l) 0 := by
    rw [← @sum_filter _ _ _ _ (fun l => l ∈ fan p) (fun _ => Classical.propDecidable _)]
    congr 1
    ext l
    simp
  simp_rw [each]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [weighted (fun p => l ∈ fan p) (f l)]
  by_cases e : f l = 0
  · simp [e]
  suffices h : hits (fun p => l ∈ fan p) = 2 by simp [h]
  refine cases_line l (C := fun w => f w ≠ 0 → hits (fun p => w ∈ fan p) = 2) ?_ ?_ e
  · intro p q nz
    have ne : p ≠ q := fun e => nz (e ▸ hl _)
    rw [hits.congr (q := fun x => x ∈ ({p,q} : Finset P)) (by intro x; simp),
      hits.member,card_pair ne]
  · intro p nz
    exact (nz (ht p)).elim

end
end TorsionRealization.Wiring
