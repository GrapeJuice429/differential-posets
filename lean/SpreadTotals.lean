import SpreadShifts

/-! # Exact block count in the full local array -/
namespace TorsionRealization.Core
open Finset
open scoped Classical
noncomputable section
variable {A X : Type} [AddCommGroup A] [Fintype A] [Fintype X] (s : Rule A X)

lemma sum_reps {V : Type} [Fintype V] (F : Finset (Finset V)) :
    (∑ v, reps F v) = ∑ b ∈ F, b.card := by
  simp only [reps, hits]
  rw [sum_comm, ← sum_coe_sort F Finset.card]
  exact sum_congr rfl fun b _ => hits.member _

omit [Fintype X] in
lemma fibers_distinct : Function.Injective (fun x : X => fiber A x) := by
  intro x y h
  change fiber A x = fiber A y at h
  have k : ((0:A),x) ∈ fiber A y := h ▸ (mem_fiber.mpr rfl : ((0:A),x) ∈ fiber A x)
  exact mem_fiber.mp k

lemma not_fiber (ha : 3 ≤ Fintype.card A) (x : X) : zeroes A X ≠ fiber A x := by
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,h⟩ := exists_ne (0 : A)
  intro k
  have ht : (a,x) ∈ fiber A x := mem_fiber.mpr rfl
  rw [← k] at ht
  exact h (mem_zeroes.mp ht)

lemma total_card (ha : 3 ≤ Fintype.card A) :
    (∑ b ∈ full s, b.card) + Fintype.card X * 3 + 3 =
      (full s).card * 3 + Fintype.card X * Fintype.card A + Fintype.card X := by
  have each (b) (hb : b ∈ full s) :
      b.card + (∑ x : X, if b = fiber A x then 3 else 0) +
          (if b = zeroes A X then 3 else 0) =
        3 + (∑ x : X, if b = fiber A x then Fintype.card A else 0) +
          (if b = zeroes A X then Fintype.card X else 0) := by
    rcases (in_full s).mp hb with ⟨x,rfl⟩ | rfl | ⟨i,j,c,rfl⟩
    · simp [(not_fiber ha x).symm, fibers_distinct.eq_iff,add_comm]
    · simp [not_fiber ha,add_comm]
    · simp [trio_size _ c,c.trio_ne_zeroes,c.trio_ne_fiber]
  have h := sum_congr rfl each
  have count (k : ℕ) : (∑ b ∈ full s, ∑ x, if b = fiber A x then k else 0) =
      Fintype.card X * k := by
    rw [sum_comm]
    simp
  simp only [sum_add_distrib,count,sum_ite_eq',zeroes_in,if_true,sum_const,smul_eq_mul] at h
  exact h

lemma total_reps [Nonempty X] (ha : 3 ≤ Fintype.card A) :
    2 * (∑ b ∈ full s, b.card) + Fintype.card X * (Fintype.card X-1) =
      Fintype.card A * Fintype.card X * (Fintype.card A * (Fintype.card X-1) + 2)
      + Fintype.card X * 2 := by
  have count (k : ℕ) : (∑ v : A × X, if v.1 = 0 then k else 0) = Fintype.card X * k := by
    rw [Fintype.sum_prod_type_right]
    simp
  have h := sum_congr (s₁ := univ) rfl (fun v _ => replication s ha v)
  simp only [sum_add_distrib,count,← mul_sum,sum_reps,sum_const,card_univ,Fintype.card_prod,
    smul_eq_mul] at h
  refine h.trans ?_
  ring

theorem full_size [Nonempty X] (ha : 3 ≤ Fintype.card A) :
    6 * (full s).card + Fintype.card X * (Fintype.card X-1) =
      Fintype.card A * Fintype.card X * (Fintype.card A * (Fintype.card X-1))
      + 6 * (Fintype.card X + 1) := by
  have h := total_card s ha
  have g := total_reps s ha
  rw [Nat.mul_add (Fintype.card A * Fintype.card X),Nat.mul_comm (Fintype.card A) (Fintype.card X)] at g
  rw [Nat.mul_comm (Fintype.card A) (Fintype.card X)]
  omega

end
end TorsionRealization.Core
