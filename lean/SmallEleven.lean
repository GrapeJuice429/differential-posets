import SmallOdd
import SmallPairContacts

/-!
# Odd torsion at eleven

The only possibly negative contribution to (10)–(11) comes from a pure
point of valence ten. Two such points would require more opposite neighbors
for their common pair than the balanced sign counts provide.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  (D : Diagram 11 P V B)

/-- A point of valence ten supported in one sign class. -/
def Pure11 (a : V → ZMod 11) (i : P) : Prop :=
  D.valence a i = 10 ∧ ∃ x, x ≠ 0 ∧ D.mass a i x = 10

variable {D} {a : V → ZMod 11} {i j : P} {e : V}

private theorem neg11 (x : ZMod 11) (hx : x ≠ 0) : x ≠ -x := odd_neg (by decide) x hx

theorem Pure11.orient (h : D.Pure11 a i) (he : e ∈ D.live a i) : D.mass a i (a e) = 10 := by
  obtain ⟨hi, x, hx, hm⟩ := h
  rcases D.mass_full (neg11 x hx) (hm.trans hi.symm) e he with h' | h' <;> simp [h', hm]

theorem Solution.pure11_counts (ha : D.Solution a) (hi : D.Pure11 a i) {x : ZMod 11}
    (hx : x ≠ 0) (hm : D.mass a i x = 10) :
    D.count a i x = 5 ∧ D.count a i (-x) = 5 := by
  have hp := ha.pure_mod (neg11 x hx) (hm.trans hi.1.symm)
  unfold mass at hm
  omega

theorem Solution.pure11_cost (ha : D.Solution a) (h : D.Pure11 a i) : D.cost a i = -170 := by
  obtain ⟨x, hx, hm⟩ := h.2
  obtain ⟨hc, hc'⟩ := ha.pure11_counts h hx hm
  unfold cost loss slack
  rw [D.opposite_pure (neg11 x hx) (hm.trans h.1.symm), h.1, hc, hc']
  norm_num

theorem Solution.pure11_unique (ha : D.Solution a) (hi : D.Pure11 a i)
    (hj : D.Pure11 a j) : i = j := by
  by_contra hne
  obtain ⟨e, he, hl⟩ := ha.maximal_pair hi.1 hne
  have hx := neg11 _ he
  have hmi := hi.orient (D.mem_live.mpr ⟨D.mem_line.mp (by rw [hl]; simp), he⟩)
  have hmj := hj.orient (D.mem_live.mpr ⟨D.mem_line.mp (by rw [hl]; simp), he⟩)
  have h : (D.upper e).card ≤ ∑ b ∈ D.upper e, (D.opposed a e b).card := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro b hb
    apply ha.opposite_needed he hl hb (D.mass_full hx (hmi.trans hi.1.symm))
      (D.mass_full hx (hmj.trans hj.1.symm))
    have hh := ha.peer_bound he hb
    rw [hl, sum_pair hne, hi.1, hj.1, card_pair hne] at hh
    omega
  have hop := D.opposed_count he
  rw [if_neg hx, add_zero, hl, sum_pair hne, (ha.pure11_counts hi he hmi).2,
    (ha.pure11_counts hj he hmj).2] at hop
  rw [D.upper_card, hl, card_pair hne, hop] at h
  omega

private theorem product_nine (x y : ℕ) (h : x + y = 9)
    (h₁ : x ≠ y + 1) (h₂ : y ≠ x + 1) : 2 * x * y ≤ 36 := by
  have hx : x ≤ 3 ∨ 6 ≤ x := by omega
  rcases hx with hx | hx
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ 3 - (x : ℤ) by omega)
      (show (0 : ℤ) ≤ 6 - (x : ℤ) by omega)]
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ (x : ℤ) - 3 by omega)
      (show (0 : ℤ) ≤ (x : ℤ) - 6 by omega)]

theorem Solution.eleven_opposite (ha : D.Solution a) (hn : ¬D.Pure11 a i)
    (hs : 9 ≤ D.valence a i) : D.opposite a i ≤ 36 := by
  have hb : D.valence a i ≤ 10 := ha.valence_bound i
  by_cases hm : ∀ e ∈ D.live a i, D.mass a i (a e) ≤ 7
  · have ho := D.opposite_bound hm
    omega
  push Not at hm
  obtain ⟨e, he, hm⟩ := hm
  have he' := (D.mem_live.mp he).2
  have hx := neg11 _ he'
  have h := D.apart_card hx a i
  by_cases h8 : D.mass a i (a e) = 8
  · have ho := D.opposite_two_parts neg11 hx a i
    have h2 : (D.apart a i (a e)).card ≤ 2 := by omega
    have hl := Nat.mul_le_mul h2 h2
    rw [h8] at ho
    omega
  have h10 : D.mass a i (a e) ≠ 10 := fun hh => hn ⟨by omega, a e, he', hh⟩
  have h9 : D.mass a i (a e) = 9 := by omega
  have hne : D.valence a i ≠ 9 := by
    intro hv
    have hp := ha.pure_mod hx (h9.trans hv.symm)
    unfold mass at h9
    omega
  have h' : D.mass a i (a e) + 1 = D.valence a i := by omega
  rw [D.opposite_nearly_pure neg11 hx h']
  exact product_nine _ _ h9 (ha.one_outlier hx h').1 (ha.one_outlier hx h').2

theorem Solution.eleven_mixed_cost (ha : D.Solution a) (hn : ¬D.Pure11 a i)
    (hi : 0 < D.valence a i) : 51 ≤ D.cost a i := by
  by_cases hs : D.valence a i ≤ 8
  · apply le_trans _ (ha.cost_small neg11 hs)
    unfold slack
    push_cast
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (D.valence a i : ℤ) - 1 by omega)
      (show (0 : ℤ) ≤ 9 - (D.valence a i : ℤ) by omega)]
  · have ho := ha.eleven_opposite hn (by omega)
    have hb := ha.valence_bound i
    have hs' : D.valence a i = 9 ∨ D.valence a i = 10 := by omega
    unfold cost loss slack
    rcases hs' with hs' | hs' <;> rw [hs'] <;> omega

theorem Solution.eleven_zero (ha : D.Solution a) : a = 0 := by
  by_cases h : ∃ i, D.Pure11 a i
  · obtain ⟨i, hi⟩ := h
    have hle : ∑ _ ∈ univ.erase i, (51 : ℤ) ≤ ∑ j ∈ univ.erase i, D.cost a j := by
      apply sum_le_sum
      intro j hj
      have hne := (mem_erase.mp hj).1.symm
      obtain ⟨e, he, hl⟩ := ha.maximal_pair hi.1 hne
      exact ha.eleven_mixed_cost (fun hj' => hne (ha.pure11_unique hi hj'))
        (D.live_pos he (by rw [hl]; simp))
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, D.points,
      nsmul_eq_mul] at hle
    have ht : ∑ j, D.cost a j ≤ 0 := ha.combined
    rw [← sum_erase_add _ _ (mem_univ i), ha.pure11_cost hi] at ht
    omega
  · push Not at h
    exact ha.zero_of_cost fun i hi => (by have := ha.eleven_mixed_cost (h i) hi; omega)

end
end TorsionRealization.Small.Diagram
