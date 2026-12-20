import Incidence
import Factorization

/-!
# Comparisons of rank gaps at parameter one

The two-step kernel recurrence bounds the sum of the previous terms by
the two next terms times the number of previous terms. This proves that
the kernel's three-step increments increase along each parity class.
The only negative three-step increment is at the initial index zero.
Consequently lags two and five, and all sums of these lags, pass through
convolution with any nonnegative sequence.
-/

namespace Differential
open Finset

local notation "K" => diff (kern 1)

/-- The first differences of the kernel increase within each parity class. -/
theorem kernel_lag_two (n : ℕ) : K n ≤ K (n+2) := by
  have hs : 0 ≤ ∑ i ∈ range n, K i := sum_nonneg (fun i _ => unit_diff_nonneg i)
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < n+2 by positivity)
  linarith only [unit_diff_step n, hs]

private lemma kernel_prefix_bound (n : ℕ) :
    ∑ i ∈ range n, K i ≤ (n:ℚ) * (K n + K (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_left (kernel_lag_two n) (Nat.cast_nonneg (α := ℚ) n)
    linarith only [ih, hm, kernel_lag_two n, unit_diff_nonneg (n+1)]

private lemma kernel_upper (n : ℕ) :
    K (n+2) ≤ 3*K n + 2*K (n+1) := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < n+2 by positivity)
  linarith only [unit_diff_step n, kernel_prefix_bound n, unit_diff_nonneg n,
    unit_diff_nonneg (n+1)]

/-- Three-step increments are nondecreasing every other step. -/
theorem kernel_lag_three_growth (n : ℕ) :
    K (n+3) - K n ≤ K (n+5) - K (n+2) := by
  have h := unit_diff_step (n+3)
  rw [sum_range_succ, sum_range_succ, sum_range_succ] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < n+5 by positivity)
  linarith only [unit_diff_step n, h, kernel_upper n, unit_diff_nonneg n]

/-- Lag three holds for the kernel except for the comparison with term zero. -/
theorem kernel_lag_three_bound {n : ℕ} (hn : 1 ≤ n) : 7/15 ≤ K (n+3) - K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => norm_num [diff_zero, diff_succ, kern, weight_zero, weight_one, weight_step, Nat.factorial_succ]
    | 2 => norm_num [diff_zero, diff_succ, kern, weight_zero, weight_one, weight_step, Nat.factorial_succ]
    | m+3 =>
      have hm := ih (m+1) (by omega) (by omega)
      linarith only [hm, kernel_lag_three_growth (m+1)]

theorem kernel_lag_three {n : ℕ} (hn : 1 ≤ n) : K n ≤ K (n+3) := by
  linarith only [kernel_lag_three_bound hn]

/-- A lag of five is a lag of two followed by a lag of three from a
positive starting index. Larger admissible lags reduce by two. -/
theorem kernel_lags {d : ℕ} (hd : 2 ≤ d) (hne : d ≠ 3) (n : ℕ) :
    K n ≤ K (n+d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h2 : d = 2
    · subst d
      exact kernel_lag_two n
    by_cases h5 : d = 5
    · subst d
      exact le_trans (kernel_lag_two n) (kernel_lag_three (n := n+2) (by omega))
    have h := ih (d-2) (by omega) (by omega) (by omega)
    rw [show n+d = n+(d-2)+2 by omega]
    exact le_trans h (kernel_lag_two _)

private lemma conv_split (q : ℕ → ℚ) (n d : ℕ) :
    conv K q (n+d) = (∑ i ∈ range d, K i * q (n+d-i)) +
      ∑ i ∈ range (n+1), K (i+d) * q (n-i) := by
  rw [conv, show n+d+1 = d+(n+1) by omega, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm d i, Nat.add_sub_add_right]

/-- The right shift of a sequence, extended by zero before the start. -/
def lag (d : ℕ) (f : ℕ → ℚ) (n : ℕ) : ℚ := if d ≤ n then f (n-d) else 0

/-- Every admissible kernel comparison is inherited by convolution. -/
theorem positive_lags (q : ℕ → ℚ) (hq : ∀ i, 0 ≤ q i)
    {d : ℕ} (hd : 2 ≤ d) (hne : d ≠ 3) (n : ℕ) :
    lag d (diff (conv (kern 1) q)) n ≤ diff (conv (kern 1) q) n := by
  rw [diff_conv_left, lag]
  by_cases h : d ≤ n
  · rw [if_pos h]
    conv_rhs => rw [← Nat.sub_add_cancel h, conv_split]
    apply le_add_of_nonneg_of_le (sum_nonneg fun i _ =>
      mul_nonneg (unit_diff_nonneg i) (hq _))
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (kernel_lags hd hne i) (hq _))
  · rw [if_neg h, conv]
    exact sum_nonneg (fun i _ => mul_nonneg (unit_diff_nonneg i) (hq _))

/-- The exceptional lag admits a quantitative estimate. Only the term
with index n in the quotient contributes a negative coefficient. -/
theorem lag_three_estimate (q : ℕ → ℚ) (hq : ∀ i, 0 ≤ q i) (n : ℕ) :
    q (n+3) + q (n+1) - q n / 3 + (7/15) * (∑ i ∈ range n, q i) ≤
    diff (conv (kern 1) q) (n+3) - diff (conv (kern 1) q) n := by
  have hsum :
      (7/15) * (∑ i ∈ range n, q i) ≤
      (∑ i ∈ range n, K (i+1+3) * q (n-(i+1))) -
      (∑ i ∈ range n, K (i+1) * q (n-(i+1))) := by
    rw [← sum_sub_distrib, ← sum_range_reflect q n, ← smul_eq_mul, smul_sum]
    apply sum_le_sum
    intro i _
    rw [smul_eq_mul, show n-1-i = n-(i+1) by omega, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (kernel_lag_three_bound (by omega)) (hq _)
  have hpre : (∑ i ∈ range 3, K i * q (n+3-i)) = q (n+3) + q (n+1) := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    norm_num [diff_zero, diff_succ, kern, weight_zero, weight_one, weight_step, Nat.factorial_succ]
    rw [show n+3-2 = n+1 by omega]
  have hzero : K 0 = 1 := by norm_num [diff_zero, diff_succ, kern, weight_zero, weight_one, weight_step, Nat.factorial_succ]
  have hthree : K 3 = 2/3 := by norm_num [diff_zero, diff_succ, kern, weight_zero, weight_one, weight_step, Nat.factorial_succ]
  rw [diff_conv_left, conv_split, hpre, sum_range_succ' _ n, conv, sum_range_succ' _ n]
  simp only [Nat.sub_zero, hzero, hthree]
  linarith only [hsum]

section IncidenceLags

variable {p : ℕ → ℕ} (hp : p 0 = 1)
  (A : ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ)
  (h01 : ∀ n i j, A n i j = 0 ∨ A n i j = 1)
  (h0 : ∀ i j, (∑ w, A 0 w i * A 0 w j) = if i = j then (1 : ℚ) else 0)
  (hS : ∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
    (∑ v, A n i v * A n j v) + if i = j then (1 : ℚ) else 0)

include hp h01 h0 hS

private lemma rank_factor_one :
    ∃ q : ℕ → ℚ, q 0 = 1 ∧ (∀ n, 0 ≤ q n) ∧
      (fun m => (p m:ℚ)) = conv (kern 1) q := by
  obtain ⟨q, hq0, hq, hfac⟩ := factorization (r := 1) (by decide)
    (Incidence.system (r := 1) A h01 h0 hS hp)
  change (fun m => Incidence.pair p m (Incidence.ones p m) (Incidence.ones p m)) =
    conv (kern 1) q at hfac
  simp_rw [Incidence.norm_ones] at hfac
  exact ⟨q, hq0, hq, hfac⟩

/-- The parameter-one Miller–Reiner comparisons for every lag at least
two except three, including indices before the start by zero extension. -/
theorem rank_lags {d : ℕ} (hd : 2 ≤ d) (hne : d ≠ 3) (n : ℕ) :
    lag d (diff (fun m => (p m:ℚ))) n ≤ diff (fun m => (p m:ℚ)) n := by
  obtain ⟨q, _, hq, hfac⟩ := rank_factor_one hp A h01 h0 hS
  rw [hfac]
  exact positive_lags q hq hd hne n

/-- Equivalently, the gap after rank n is at most the gap after rank n+d. -/
theorem rank_gap_lags {d : ℕ} (hd : 2 ≤ d) (hne : d ≠ 3) (n : ℕ) :
    p (n+1) + p (n+d) ≤ p (n+d+1) + p n := by
  have h := rank_lags hp A h01 h0 hS hd hne (n+d+1)
  rw [lag, if_pos (by omega), show n+d+1-d = n+1 by omega, diff_succ, diff_succ] at h
  have h' : (p (n+1):ℚ) + p (n+d) ≤ p (n+d+1) + (p n:ℚ) := by linarith only [h]
  exact_mod_cast h'

/-- The strict two-step growth at parameter one needed in Shah's criterion. -/
theorem strict_gap_two (n : ℕ) :
    p (n+1) + p (n+2) < p (n+3) + p n := by
  obtain ⟨q, hq0, hq, hfac⟩ := rank_factor_one hp A h01 h0 hS
  have hk : K (n+1) < K (n+1+2) := by
    have hpos : 0 < ∑ i ∈ range (n+1), K i := by
      rw [sum_range_succ']
      have h' : 0 ≤ ∑ i ∈ range n, K (i+1) := sum_nonneg fun i _ => unit_diff_nonneg _
      have hz : K 0 = 1 := by norm_num [diff_zero, diff_succ, kern, weight_zero, weight_one, weight_step, Nat.factorial_succ]
      linarith
    apply lt_of_mul_lt_mul_left _ (show (0:ℚ) ≤ (↑(n+1:ℕ):ℚ)+2 by positivity)
    linarith only [unit_diff_step (n+1), hpos]
  have hconv : diff (fun m => (p m : ℚ)) (n+1) <
      diff (fun m => (p m : ℚ)) (n+3) := by
    rw [hfac, diff_conv_left, show n+3 = n+1+2 by omega, conv_split q (n+1) 2]
    apply lt_add_of_nonneg_of_lt (sum_nonneg fun i _ =>
      mul_nonneg (unit_diff_nonneg i) (hq _))
    conv_rhs => rw [sum_range_succ]
    rw [conv, sum_range_succ, Nat.sub_self, hq0, mul_one, mul_one]
    exact add_lt_add_of_le_of_lt
      (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (kernel_lag_two i) (hq _))) hk
  rw [diff_succ, diff_succ] at hconv
  have h' : (p (n+1):ℚ) + p (n+2) < p (n+3) + (p n:ℚ) := by linarith only [hconv]
  exact_mod_cast h'

/-- At lag three the remaining obstruction is bounded in terms of the
nonnegative quotient. This estimate alone does not settle that lag. -/
theorem rank_lag_three_estimate :
    ∃ q : ℕ → ℚ, q 0 = 1 ∧ (∀ n, 0 ≤ q n) ∧
      (fun m => (p m:ℚ)) = conv (kern 1) q ∧
      ∀ n, q (n+3) + q (n+1) - q n / 3 + (7/15) * (∑ i ∈ range n, q i) ≤
        diff (fun m => (p m:ℚ)) (n+3) - diff (fun m => (p m:ℚ)) n := by
  obtain ⟨q, hq0, hq, hfac⟩ := rank_factor_one hp A h01 h0 hS
  refine ⟨q, hq0, hq, hfac, fun n => ?_⟩
  rw [hfac]
  exact lag_three_estimate q hq n

end IncidenceLags

end Differential
