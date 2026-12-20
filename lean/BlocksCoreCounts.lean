import BlocksSteiner

/-! # Replication numbers of the full core design -/
namespace TorsionRealization.Core
open Finset
open scoped Classical
noncomputable section

variable {A X : Type} [AddCommGroup A] [Fintype A] [Fintype X] (s : Rule A X)

private lemma fiber_not_zeroes (ha : 3 ≤ Fintype.card A) (x : X) :
    fiber A x ≠ zeroes A X := by
  intro h
  have one : (univ : Finset A).card ≤ 1 := by
    apply card_le_one.mpr
    intro a _ b _
    have e (c : A) : c = 0 := by
      have k : (c,x) ∈ fiber A x := mem_fiber.mpr rfl
      rw [h] at k
      exact mem_zeroes.mp k
    exact (e a).trans (e b).symm
  rw [card_univ] at one
  omega

omit [Fintype A] in
lemma Cross.trio_ne_zeroes {i j : A × X} (c : Cross i j) :
    trio s i j ≠ zeroes A X := by
  intro he
  have hi : i ∈ trio s i j := by simp [trio]
  have hj : j ∈ trio s i j := by simp [trio]
  rw [he] at hi hj
  exact c.2.elim (· (mem_zeroes.mp hi)) (· (mem_zeroes.mp hj))

omit [Fintype X] in
lemma Cross.trio_ne_fiber {i j : A × X} (c : Cross i j) (x : X) :
    trio s i j ≠ fiber A x := by
  intro he
  have hi : i ∈ trio s i j := by simp [trio]
  have hj : j ∈ trio s i j := by simp [trio]
  rw [he] at hi hj
  exact c.1 ((mem_fiber.mp hi).trans (mem_fiber.mp hj).symm)

private theorem adjust (ha : 3 ≤ Fintype.card A) (v : A × X) (b : Finset (A × X))
    (hb : b ∈ pencil (full s) v) :
    b.card - 1 + ((if b = fiber A v.2 then 2 else 0) + (if b = zeroes A X then 2 else 0)) =
      2 + ((if b = fiber A v.2 then Fintype.card A - 1 else 0) +
        (if b = zeroes A X then Fintype.card X - 1 else 0)) := by
  obtain ⟨bf,hv⟩ := mem_pencil.mp hb
  rcases (in_full s).mp bf with ⟨x,rfl⟩ | rfl | ⟨i,j,c,rfl⟩
  · have hx := mem_fiber.mp hv
    simp [hx,fiber_not_zeroes ha,add_comm]
  · simp [(fiber_not_zeroes ha v.2).symm, add_comm]
  · simp [trio_size _ c, c.trio_ne_zeroes, c.trio_ne_fiber]

theorem replication [Nonempty X] (ha : 3 ≤ Fintype.card A) (v : A × X) :
    2 * reps (full s) v + (if v.1 = 0 then Fintype.card X - 1 else 0) =
      Fintype.card A * (Fintype.card X - 1) + 2 + if v.1 = 0 then 2 else 0 := by
  have h := sum_congr rfl (adjust s ha v)
  simp only [sum_add_distrib, (full_partition s).pencil_sum (mem_univ v),
    card_univ, Fintype.card_prod, sum_ite_eq', mem_pencil, fiber_in, zeroes_in,
    mem_fiber, mem_zeroes, and_self, true_and, if_true, sum_const, smul_eq_mul] at h
  rw [reps_eq_card]
  have hi := Fintype.card_pos (α := X)
  have e : Fintype.card A * (Fintype.card X - 1) + Fintype.card A =
      Fintype.card A * Fintype.card X := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hi]
  omega

end
end TorsionRealization.Core
