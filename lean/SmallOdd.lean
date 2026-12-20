import SmallPure

/-!
# The odd-prime cases through ten

Combining (10) and (11) first avoids a separate analysis of equality cases
at parameters six and seven. At nine equality forces every active point to
have valence eight. At ten a valence-nine point needs the extra zero sum.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

def cost (a : V → A) (i : P) : ℤ := ((r : ℤ) + 6) * D.loss a i - (r : ℤ) * D.slack a i

theorem cost_eq (a : V → A) (i : P) :
    D.cost a i = ((r : ℤ) + 6) * (4 * (D.valence a i : ℤ) - D.opposite a i) +
      6 * D.slack a i := by
  unfold cost loss slack
  ring

variable {D} {a : V → A} {i : P}

theorem Solution.slack_nonneg (ha : D.Solution a) (i : P) : 0 ≤ D.slack a i := by
  have := ha.valence_bound i
  have := D.positive
  exact mul_nonneg (Int.natCast_nonneg _) (by omega)

theorem Solution.cost_eq_zero (ha : D.Solution a) (h : ∀ i, 0 ≤ D.cost a i) (i : P) :
    D.cost a i = 0 := by
  have h' : ∑ j, D.cost a j ≤ 0 := ha.combined
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp
    (le_antisymm h' (sum_nonneg (fun j _ => h j))) i (mem_univ _)

theorem Solution.zero_of_cost (ha : D.Solution a)
    (h : ∀ i, 0 < D.valence a i → 0 < D.cost a i) : a = 0 := by
  have hn (i : P) : 0 ≤ D.cost a i := by
    by_cases hi : 0 < D.valence a i
    · exact (h i hi).le
    · have hz := Nat.eq_zero_of_not_pos hi
      have he := card_eq_zero.mp (show (D.live a i).card = 0 from hz)
      simp [cost, loss, slack, opposite, hz, he]
  by_contra hne
  obtain ⟨i, hi⟩ := D.has_label hne
  exact (h i hi).ne' (ha.cost_eq_zero hn i)

theorem Solution.cost_small [Fintype A] (_ha : D.Solution a)
    (hneg : ∀ x : A, x ≠ 0 → x ≠ -x) (hs : D.valence a i ≤ 8) :
    6 * D.slack a i ≤ D.cost a i := by
  have ho := D.opposite_square hneg a i
  have ho' : (D.opposite a i : ℤ) ≤ 4 * D.valence a i := by
    have h' := Nat.mul_le_mul_left (D.valence a i) hs
    omega
  rw [D.cost_eq]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr ho'))

theorem Solution.cost_small_eq [Fintype A] (ha : D.Solution a)
    (hneg : ∀ x : A, x ≠ 0 → x ≠ -x) (hs : D.valence a i ≤ 8) (hi : 0 < D.valence a i)
    (hc : D.cost a i = 0) :
    D.valence a i = 8 ∧ r = 9 ∧ D.opposite a i = 32 := by
  have h := ha.cost_small hneg hs
  have hn := ha.slack_nonneg i
  have hsl : D.slack a i = 0 := by omega
  have hr : r = D.valence a i + 1 := by
    have ht := (mul_eq_zero.mp hsl).resolve_left (by omega)
    omega
  rw [D.cost_eq, hsl, mul_zero, add_zero] at hc
  have ho := (mul_eq_zero.mp hc).resolve_left (by omega)
  have hq := D.opposite_square hneg a i
  have hs' : D.valence a i = 8 := by
    by_contra hh
    have := Nat.mul_le_mul_left (D.valence a i) (show D.valence a i ≤ 7 by omega)
    omega
  omega

theorem Solution.odd_small_zero [Fintype A] (ha : D.Solution a)
    (hneg : ∀ x : A, x ≠ 0 → x ≠ -x) (hr : r ≤ 8) : a = 0 := by
  apply ha.zero_of_cost
  intro i hi
  have hb := ha.valence_bound i
  have hs := ha.cost_small hneg (show D.valence a i ≤ 8 by omega)
  have hn := ha.slack_nonneg i
  by_contra! hc
  have ht := ha.cost_small_eq hneg (show D.valence a i ≤ 8 by omega) hi (by omega)
  omega

theorem Solution.nine_counts {D : Diagram 9 P V B} [Fintype A] (ha : D.Solution a)
    (hneg : ∀ x : A, x ≠ 0 → x ≠ -x) (hne : a ≠ 0) (i : P) :
    D.valence a i = 8 ∧ D.opposite a i = 32 := by
  have hc (j : P) : 0 ≤ D.cost a j :=
    (by have := ha.slack_nonneg j; have := ha.cost_small hneg (ha.valence_bound j); omega)
  have hs (j : P) (hj : 0 < D.valence a j) : D.valence a j = 8 ∧ D.opposite a j = 32 :=
    (ha.cost_small_eq hneg (ha.valence_bound j) hj (ha.cost_eq_zero hc j)).imp_right And.right
  obtain ⟨j, hj⟩ := D.has_label hne
  by_cases h : j = i
  · exact h ▸ hs j hj
  obtain ⟨e, he, hline⟩ := ha.maximal_pair (hs j hj).1 h
  exact hs i (D.live_pos he (by rw [hline]; simp))

theorem Solution.ten_odd_zero {D : Diagram 10 P V B} {a : V → ZMod 5} (ha : D.Solution a) :
    a = 0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hneg := odd_neg (p := 5) (by decide)
  apply ha.zero_of_cost
  intro i hi
  by_cases hs : D.valence a i ≤ 8
  · have hc := ha.cost_small hneg hs
    have hn := ha.slack_nonneg i
    by_contra! hh
    have ht := ha.cost_small_eq hneg hs hi (by omega)
    omega
  have hs' : D.valence a i = 9 := by have := ha.valence_bound i; omega
  suffices ho : D.opposite a i < 36 by
    unfold cost loss slack
    rw [hs']
    omega
  by_cases hm : ∀ e ∈ D.live a i, D.mass a i (a e) ≤ 7
  · have ho := D.opposite_bound hm
    rw [hs'] at ho
    omega
  push Not at hm
  obtain ⟨e, he, hm⟩ := hm
  have hx := hneg _ (D.mem_live.mp he).2
  have h := D.apart_card hx a i
  by_cases h8 : D.mass a i (a e) = 8
  · have ho := D.opposite_two_parts hneg hx a i
    rw [h8, show (D.apart a i (a e)).card = 1 by omega] at ho
    omega
  have hm' : D.mass a i (a e) = D.valence a i := by omega
  have hp := ha.pure_mod hx hm'
  rw [D.opposite_pure hx hm']
  unfold mass at hm'
  have h' : (D.count a i (a e) = 7 ∧ D.count a i (-a e) = 2) ∨
      (D.count a i (a e) = 2 ∧ D.count a i (-a e) = 7) := by omega
  rcases h' with h' | h' <;> rw [h'.1, h'.2] <;> decide

end
end TorsionRealization.Small.Diagram
