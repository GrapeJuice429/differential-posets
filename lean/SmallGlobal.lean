import SmallContacts

/-!
# Global inequalities for the active lines

Double-counting the weighted contacts gives (10). Charging each line of
size at least three at each of its points gives (11). The resulting
linear combination specializes to (13) for ternary labels at twelve.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

/-- The sum of the excesses of line sizes over two. -/
def excess (a : V → A) : ℕ := ∑ e ∈ active a, ((D.line e).card - 2)

/-- The summand on the left of (10). -/
def loss (a : V → A) (i : P) : ℤ :=
  (D.valence a i : ℤ) * ((r : ℤ) + 3 - D.valence a i) - D.opposite a i

/-- The summand on the left of (11). -/
def slack (a : V → A) (i : P) : ℤ :=
  (D.valence a i : ℤ) * ((r : ℤ) - 1 - D.valence a i)

/-- The summand of (13), using the opposite count for labels of odd order. -/
def J (a : V → A) (i : P) : ℤ :=
  (D.valence a i : ℤ) * (23 - D.valence a i) - 3 * D.opposite a i

theorem score_total (a : V → A) :
    ∑ e ∈ active a, ∑ i ∈ D.line e, D.score a e i =
      ∑ i, (D.valence a i * D.valence a i + D.opposite a i) := by
  rw [← D.live_sum a (fun i e => D.score a e i)]
  simp [score, sum_add_distrib, opposite, valence]

variable {D} {a : V → A}

theorem Solution.incidence (ha : D.Solution a) :
    ∑ i, D.valence a i = 2 * (active a).card + D.excess a := by
  rw [D.sum_valence, excess, mul_comm, ← Nat.cast_id (active a).card, ← nsmul_eq_mul,
    ← sum_const, ← sum_add_distrib]
  exact sum_congr rfl fun _ he => (Nat.add_sub_of_le (ha.line_size (mem_active.mp he))).symm

theorem Solution.score_total_le (ha : D.Solution a) :
    2 * r * (active a).card + 3 * (∑ i, D.valence a i) ≤
      ∑ i, (D.valence a i * D.valence a i + D.opposite a i) := by
  rw [← D.score_total, D.sum_valence, mul_sum, mul_comm (2 * r),
    ← Nat.cast_id (active a).card, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun _ he => ha.score_weak (mem_active.mp he)

/-- Inequality (10). -/
theorem Solution.loss_sum (ha : D.Solution a) :
    ∑ i, D.loss a i ≤ (r : ℤ) * D.excess a := by
  have h : 2 * (r : ℤ) * (active a).card + 3 * (∑ i, (D.valence a i : ℤ)) ≤
      ∑ i, ((D.valence a i : ℤ) * D.valence a i + D.opposite a i) := by
    exact_mod_cast ha.score_total_le
  have hi : ∑ i, (D.valence a i : ℤ) = 2 * (active a).card + (D.excess a : ℤ) := by
    exact_mod_cast ha.incidence
  have he (i : P) : D.loss a i =
      ((r : ℤ) + 3) * D.valence a i - (D.valence a i * (D.valence a i : ℤ) + D.opposite a i) := by
    unfold loss
    ring
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum]
  linear_combination h + (r : ℤ) * hi

/-- The line-by-line part of (11). -/
theorem Solution.excess_line (ha : D.Solution a) :
    (r + 6) * D.excess a ≤
      ∑ i, D.valence a i * (∑ e ∈ D.live a i, ((D.line e).card - 2)) := by
  simp_rw [mul_sum]
  rw [D.live_sum a (fun i e => D.valence a i * ((D.line e).card - 2)), excess, mul_sum]
  apply sum_le_sum
  intro e he
  rw [← sum_mul]
  by_cases hk : (D.line e).card ≤ 2
  · simp [Nat.sub_eq_zero_of_le hk]
  · have hl := ha.line_lower (mem_active.mp he)
    exact Nat.mul_le_mul_right _ (by omega)

/-- Inequality (11). -/
theorem Solution.slack_sum (ha : D.Solution a) :
    ((r : ℤ) + 6) * D.excess a ≤ ∑ i, D.slack a i := by
  have h : ((r : ℤ) + 6) * D.excess a ≤
      ∑ i, (D.valence a i : ℤ) * ((∑ e ∈ D.live a i, ((D.line e).card - 2) : ℕ) : ℤ) := by
    exact_mod_cast ha.excess_line
  apply h.trans
  apply sum_le_sum
  intro i _
  have := ha.valence_budget i
  have := D.positive
  exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)

/-- Eliminate the excess to obtain a condition purely on the point data. -/
theorem Solution.combined (ha : D.Solution a) :
    ∑ i, (((r : ℤ) + 6) * D.loss a i - (r : ℤ) * D.slack a i) ≤ 0 := by
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  linear_combination ((r : ℤ) + 6) * ha.loss_sum + (r : ℤ) * ha.slack_sum

/-- Inequality (13), including its use for vector-valued labels. -/
theorem Solution.J_sum {D : Diagram 12 P V B} (ha : D.Solution a) :
    ∑ i, D.J a i ≤ 0 := by
  have h := ha.combined
  have he (i : P) : (((12 : ℕ) : ℤ) + 6) * D.loss a i - ((12 : ℕ) : ℤ) * D.slack a i =
      6 * D.J a i := by
    unfold J loss slack
    push_cast
    ring
  simp_rw [he] at h
  rw [← mul_sum] at h
  omega

end
end TorsionRealization.Small.Diagram
