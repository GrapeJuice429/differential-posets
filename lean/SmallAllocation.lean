import SmallSignedBudget

/-!
# Integral allocation of the signed budget

An incidence with a nonpair of size `k` receives the binary valence plus
`2k - 4`, and two more units for `k ≥ 4`. For multiplicity at least two
this fits the first two terms of the point budget. At multiplicity one
the squared sign difference contributes one, and the extra capacity
hypothesis supplies the two further units. Each nonpair would now receive
strictly more than its contribution to the right side of (15).
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {A : Type*} [AddCommGroup A]
  (D : Diagram 12 P V B)

def allotment (F : A →+ ZMod 2) (a : V → A) (i : P) (e : V) : ℤ :=
  if (D.line e).card = 2 then 0 else
    (D.valence (F ∘ a) i : ℤ) + 2 * (D.line e).card - 4 +
      (if 4 ≤ (D.line e).card then 2 else 0)

variable {D} {F : A →+ ZMod 2} {a : V → A} {x : A} {i : P} {e : V}

private theorem bulk_bound {k : ℕ} {c s : ℤ} (hk : 2 ≤ k) (hc : 2 ≤ c) (hs : c ≤ s) :
    (if k = 2 then 0 else s + 2 * (k : ℤ) - 4 + (if 4 ≤ k then 2 else 0)) ≤
      2 * c * ((k : ℤ) - 2) + (s - c) := by
  by_cases h2 : k = 2
  · simp [h2, hs]
  rw [if_neg h2]
  by_cases h4 : 4 ≤ k
  · rw [if_pos h4]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 4 by omega)
      (show 0 ≤ c - 2 by omega)]
  · rw [show k = 3 by omega]
    norm_num
    omega

theorem Solution.signed_slack (ha : D.Solution a) (x : A) (i : P) :
    ∑ e ∈ D.signed a i x, (((D.line e).card : ℤ) - 2) ≤ 11 - (D.valence a i : ℤ) := by
  have hb := ha.valence_budget i
  have hs := sum_le_sum_of_subset (f := fun f => (D.line f).card - 2) (D.signed_sub a x i)
  dsimp only at hs
  have h' : (∑ e ∈ D.signed a i x, ((D.line e).card - 2) : ℕ) + D.valence a i ≤ 11 := by
    omega
  have he : ∑ e ∈ D.signed a i x, (((D.line e).card : ℤ) - 2) =
      ((∑ e ∈ D.signed a i x, ((D.line e).card - 2) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro e he
    rw [Nat.cast_sub (ha.line_size (D.mem_live.mp (D.signed_sub a x i he)).2), Nat.cast_ofNat]
  rw [he]
  omega

theorem Solution.allotment_bulk (ha : D.Solution a) (h : OddDirection F x)
    (hm : 2 ≤ D.mass a i x) :
    ∑ e ∈ D.signed a i x, D.allotment F a i e ≤ D.penalty F a x i := by
  have hm' : 2 ≤ (D.mass a i x : ℤ) := by omega
  have hs : (D.mass a i x : ℤ) ≤ D.valence (F ∘ a) i := by exact_mod_cast D.mass_project h a i
  have hle : ∑ e ∈ D.signed a i x, D.allotment F a i e ≤
      ∑ e ∈ D.signed a i x, (2 * (D.mass a i x : ℤ) * (((D.line e).card : ℤ) - 2) +
        ((D.valence (F ∘ a) i : ℤ) - D.mass a i x)) := by
    apply sum_le_sum
    intro e he
    exact bulk_bound (ha.line_size (D.mem_live.mp (D.signed_sub a x i he)).2) hm' hs
  rw [sum_add_distrib, ← mul_sum, sum_const, D.signed_card h.neg, nsmul_eq_mul] at hle
  have ht := mul_le_mul_of_nonneg_left (ha.signed_slack x i)
    (show 0 ≤ 2 * (D.mass a i x : ℤ) by omega)
  unfold penalty
  linear_combination hle + ht + sq_nonneg ((D.count a i x : ℤ) - D.count a i (-x))

theorem Solution.allotment_one (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (hm : D.mass a i x = 1) :
    ∑ e ∈ D.signed a i x, D.allotment F a i e ≤ D.penalty F a x i := by
  obtain ⟨e, he⟩ := card_eq_one.mp ((D.signed_card h.neg a i).trans hm)
  rw [he, sum_singleton]
  obtain ⟨hi, he'⟩ := D.mem_signed_iff.mp (show e ∈ D.signed a i x by rw [he]; simp)
  have ht := ha.line_valence (mem_signLines.mp he').1 hi
  have hh := hex e he'
  by_cases hk : (D.line e).card = 2
  · rw [allotment, if_pos hk]
    exact ha.penalty_nonneg h i
  have hd : ((D.count a i x : ℤ) - D.count a i (-x)) ^ 2 = 1 := by
    unfold mass at hm
    have hp : (D.count a i x = 0 ∧ D.count a i (-x) = 1) ∨
        (D.count a i x = 1 ∧ D.count a i (-x) = 0) := by omega
    rcases hp with hp | hp <;> rw [hp.1, hp.2] <;> decide
  rw [allotment, if_neg hk, penalty, hm, hd]
  push_cast
  split
  · next h4 =>
    have := hh h4 i hi hm
    omega
  · omega

theorem Solution.allotment_point (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (i : P) :
    ∑ e ∈ D.signed a i x, D.allotment F a i e ≤ D.penalty F a x i := by
  by_cases h0 : D.mass a i x = 0
  · rw [card_eq_zero.mp ((D.signed_card h.neg a i).trans h0), sum_empty]
    exact ha.penalty_nonneg h i
  by_cases h1 : D.mass a i x = 1
  · exact ha.allotment_one h hex h1
  · exact ha.allotment_bulk h (by omega)

/-- Every nonpair receives a strict excess, including at sizes four to six. -/
theorem Solution.allotment_strict (ha : D.Solution a) (h : OddDirection F x)
    (he : e ∈ signLines a x) (hk : (D.line e).card ≠ 2) :
    18 * (((D.line e).card : ℤ) - 2) < ∑ i ∈ D.line e, D.allotment F a i e := by
  have hs := ha.line_size (mem_signLines.mp he).1
  have ht : 12 + 2 * ((D.line e).card : ℤ) ≤ ∑ i ∈ D.line e, (D.valence (F ∘ a) i : ℤ) := by
    exact_mod_cast (ha.map F).line_lower (show (F ∘ a) e ≠ 0 from
      h.project_ne (mem_signLines.mp he).2)
  simp only [allotment, if_neg hk, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  by_cases h4 : 4 ≤ (D.line e).card
  · rw [if_pos h4]
    nlinarith [sq_nonneg (2 * ((D.line e).card : ℤ) - 9)]
  · rw [if_neg h4]
    rw [show (D.line e).card = 3 by omega] at ht ⊢
    omega

theorem Solution.allotment_line (ha : D.Solution a) (h : OddDirection F x)
    (he : e ∈ signLines a x) :
    18 * (((D.line e).card : ℤ) - 2) ≤ ∑ i ∈ D.line e, D.allotment F a i e := by
  by_cases hk : (D.line e).card = 2
  · simp [allotment, hk]
  · exact (ha.allotment_strict h he hk).le

theorem Solution.signed_pair (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (he : e ∈ signLines a x) : (D.line e).card = 2 := by
  have hle : ∑ e ∈ signLines a x, ∑ i ∈ D.line e, D.allotment F a i e ≤
      ∑ e ∈ signLines a x, 18 * (((D.line e).card : ℤ) - 2) := by
    rw [← D.signed_exchange a x (D.allotment F a)]
    exact (sum_le_sum fun i _ => ha.allotment_point h hex i).trans (ha.penalty_sum h)
  by_contra hk
  exact (sum_lt_sum (fun _ hf => ha.allotment_line h hf) ⟨e, he, ha.allotment_strict h he hk⟩).not_ge hle

end
end TorsionRealization.Small.Diagram
