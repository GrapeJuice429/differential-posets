import Defs

/-!
# Lower bounds from the rank-series kernel

The two-step recurrence below is preserved, with shifted coefficients, when
taking first differences.  This gives a direct induction on the difference
order, without operations on formal power series.
-/

namespace Differential
open Finset

/-- Cross term from squaring the recurrence for the weights. -/
private def crossTerm (r n : ℕ) : ℚ :=
  (r : ℚ)^(n+1) * ((n+1).factorial : ℚ) * weights r (n+1) * weights r n

private lemma cross_succ {r : ℕ} (hr : 0 < r) (n : ℕ) :
    crossTerm r (n+1) = crossTerm r n + r * kern r (n+1) := by
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have hn : 0 < (n:ℚ)+2 := by positivity
  unfold crossTerm kern
  rw [weight_step, pow_succ _ (n+1), Nat.factorial_succ (n+1)]
  push_cast
  field_simp
  ring

private lemma cross_sum {r : ℕ} (hr : 0 < r) (n : ℕ) :
    crossTerm r n = r * ∑ i ∈ range (n+1), kern r i := by
  induction n with
  | zero => simp [crossTerm, kern, weight_zero, weight_one, Nat.factorial]
  | succ n ih => rw [cross_succ hr, ih, sum_range_succ _ (n+1), mul_add]

private lemma square_step {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ((n:ℚ)+2) * kern r (n+2) =
      r * kern r (n+1) + ((n:ℚ)+1) * kern r n + 2 * crossTerm r n := by
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have hn : 0 < (n:ℚ)+2 := by positivity
  unfold kern crossTerm
  rw [weight_step, pow_succ _ (n+1), pow_succ _ n, Nat.factorial_succ (n+1),
    Nat.factorial_succ n]
  push_cast
  field_simp
  ring

/-- The coefficients of the recurrence remain nonnegative up to order r. -/
private structure StepLaw (r k : ℕ) (f : ℕ → ℚ) : Prop where
  at_zero : f 0 = 1
  at_one : f 1 = (r:ℚ) - k
  step (n : ℕ) : ((n:ℚ)+2) * f (n+2) =
    ((r:ℚ)-k) * f (n+1) + ((n:ℚ)+1+2*r-k) * f n +
    2*r * ∑ i ∈ range n, f i

private lemma kern_law {r : ℕ} (hr : 0 < r) : StepLaw r 0 (kern r) := by
  constructor
  · simp [kern, weight_zero]
  · simp [kern, weight_one]
  · intro n
    rw [square_step hr, cross_sum hr, sum_range_succ]
    push_cast
    ring

private lemma sum_diff (f : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (n+1), diff f i = f n := by
  induction n with
  | zero => simp [diff_zero]
  | succ n ih => rw [sum_range_succ, ih, diff_succ]; ring

private lemma diff_law {r k : ℕ} {f : ℕ → ℚ} (h : StepLaw r k f) :
    StepLaw r (k+1) (diff f) := by
  constructor
  · exact h.at_zero
  · rw [diff_succ, h.at_one, h.at_zero, Nat.cast_add_one]
    ring
  · intro n
    cases n with
    | zero =>
      have h₂ := h.step 0
      simp [h.at_zero, h.at_one] at h₂
      simp [diff_zero, diff_succ, h.at_zero, h.at_one]
      linarith only [h₂]
    | succ n =>
      have h₂ := h.step (n+1)
      rw [sum_range_succ] at h₂
      rw [sum_diff]
      simp only [diff_succ, Nat.cast_succ] at h₂ ⊢
      linarith only [h₂, h.step n]

private lemma iter_law {r : ℕ} (hr : 0 < r) (k : ℕ) :
    StepLaw r k (iterDiff k (kern r)) := by
  induction k with
  | zero => exact kern_law hr
  | succ k ih =>
    unfold iterDiff
    rw [Function.iterate_succ_apply']
    exact diff_law ih

/-- Discarding two nonnegative contributions leaves a uniform comparison
between terms two steps apart. -/
private lemma two_step {r k : ℕ} {f : ℕ → ℚ} (h : StepLaw r k f)
    (hr : 0 < r) (hk : k ≤ r) (n : ℕ)
    (h₀ : 0 ≤ f n) (h₁ : 0 ≤ f (n+1)) (hs : 0 ≤ ∑ i ∈ range n, f i) :
    ((n:ℚ)+2) * f n + 2 * (∑ i ∈ range n, f i) ≤ ((n:ℚ)+2) * f (n+2) := by
  have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
  have hk' : (k:ℚ) ≤ r := by exact_mod_cast hk
  have ha := mul_nonneg (sub_nonneg.mpr hk') h₁
  have hb := mul_nonneg (show 0 ≤ (2:ℚ)*r-k-1 by linarith) h₀
  have hc := mul_nonneg (sub_nonneg.mpr hr') hs
  rw [h.step]
  linarith only [ha, hb, hc]

private structure Estimates (f : ℕ → ℚ) (n : ℕ) : Prop where
  nonneg : 0 ≤ f n
  half : 2 ≤ n → 1/2 ≤ f n
  linear : 2 ≤ n → ((n:ℚ)-1)/4 ≤ f n
  sum_bound : (n:ℚ)/2 ≤ ∑ i ∈ range n, f i

private lemma iter_estimates {r k : ℕ} {f : ℕ → ℚ} (h : StepLaw r k f)
    (hr : 0 < r) (hk : k ≤ r) (n : ℕ) : Estimates f n := by
  have h1 : 0 ≤ f 1 := h.at_one.symm ▸ sub_nonneg.mpr (Nat.cast_le.mpr hk)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      constructor <;> norm_num [h.at_zero]
    | 1 =>
      constructor <;> norm_num [h.at_zero]
      exact h1
    | m+2 =>
      have hm := ih m (by omega)
      have hm' := ih (m+1) (by omega)
      have hs : 0 ≤ ∑ i ∈ range m, f i :=
        le_trans (show (0:ℚ) ≤ (m:ℚ)/2 from div_nonneg (Nat.cast_nonneg _) (by norm_num)) hm.sum_bound
      have hcmp := two_step h hr hk m hm.nonneg hm'.nonneg hs
      have hpos : 0 < (m:ℚ)+2 := by positivity
      have hmono : f m ≤ f (m+2) := by
        apply le_of_mul_le_mul_left _ hpos
        linarith only [hcmp, hs]
      have hhalf : 1/2 ≤ f (m+2) := by
        match m with
        | 0 => rw [h.at_zero] at hmono; linarith only [hmono]
        | 1 =>
          norm_num [h.at_zero] at hcmp
          linarith only [hcmp, h1]
        | l+2 => exact le_trans (hm.half (by omega)) hmono
      refine ⟨le_trans hm.nonneg hmono, fun _ => hhalf, fun _ => ?_, ?_⟩
      · by_cases h2 : 2 ≤ m
        · have hh : (2:ℚ) ≤ m := by exact_mod_cast h2
          have ht : f m + 1/2 ≤ f (m+2) := by
            apply le_of_mul_le_mul_left _ hpos
            linarith only [hcmp, hm.sum_bound, hh]
          push_cast
          linarith only [ht, hm.linear h2]
        · have hh : (m:ℚ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
          push_cast
          linarith only [hhalf, hh]
      · rw [sum_range_succ]
        by_cases h2 : 2 ≤ m+1
        · have ht := hm'.half h2
          have hb := hm'.sum_bound
          push_cast at hb ⊢
          linarith only [ht, hb]
        · have hm0 : m = 0 := by omega
          subst m
          norm_num [h.at_zero]
          exact h1

/-- For parameter one, the kernel's first difference is nonnegative. -/
lemma unit_diff_nonneg (n : ℕ) : 0 ≤ diff (kern 1) n :=
  (iter_estimates (iter_law (r := 1) (by decide) 1) (by decide) le_rfl n).nonneg

/-- The specialization used for comparisons of gaps several ranks apart. -/
lemma unit_diff_step (n : ℕ) :
    ((n:ℚ)+2) * diff (kern 1) (n+2) =
    ((n:ℚ)+2) * diff (kern 1) n + 2 * ∑ i ∈ range n, diff (kern 1) i := by
  have h := (iter_law (r := 1) (by decide) 1).step n
  simp only [iterDiff, Function.iterate_one, Nat.cast_one] at h
  linarith only [h]

lemma diff_conv_left (f q : ℕ → ℚ) :
    diff (conv f q) = conv (diff f) q := by
  funext n
  cases n with
  | zero => simp [conv, diff_zero]
  | succ n =>
    rw [diff_succ, conv, conv, conv]
    rw [sum_range_succ' _ (n+1), sum_range_succ' (fun i => diff f i * q (n+1-i)) (n+1)]
    simp only [diff_zero, diff_succ, Nat.succ_sub_succ_eq_sub, sub_mul, sum_sub_distrib]
    ring

private lemma iter_conv_left (f q : ℕ → ℚ) (k : ℕ) :
    iterDiff k (conv f q) = conv (iterDiff k f) q := by
  unfold iterDiff
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, diff_conv_left, Function.iterate_succ_apply']

/-- Any nonnegative rank-series quotient with constant coefficient one
inherits these lower bounds through the full range of orders k ≤ r. -/
theorem positive_diffs {r k : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (q : ℕ → ℚ) (hq0 : q 0 = 1) (hq : ∀ n, 0 ≤ q n)
    {n : ℕ} (hn : 2 ≤ n) :
    ((n:ℚ)-1)/4 ≤ iterDiff k (conv (kern r) q) n := by
  have h := iter_estimates (iter_law hr k) hr hk
  rw [iter_conv_left, conv, sum_range_succ, Nat.sub_self, hq0, mul_one]
  exact le_trans ((h n).linear hn) (le_add_of_nonneg_left (sum_nonneg
    (fun i _ => mul_nonneg (h i).nonneg (hq _))))


lemma kernel_nonneg {r k : ℕ} (hr : 0 < r) (hk : k ≤ r) (n : ℕ) :
    0 ≤ iterDiff k (kern r) n :=
  (iter_estimates (iter_law hr k) hr hk n).nonneg

lemma kernel_linear {r k n : ℕ} (hr : 0 < r) (hk : k ≤ r) (hn : 2 ≤ n) :
    ((n:ℚ)-1)/4 ≤ iterDiff k (kern r) n :=
  (iter_estimates (iter_law hr k) hr hk n).linear hn

lemma kernel_two_step {r k : ℕ} (hr : 0 < r) (hk : k ≤ r) (n : ℕ) :
    2 * (r:ℚ) * ∑ i ∈ range n, iterDiff k (kern r) i ≤
    ((n:ℚ)+2) * (iterDiff k (kern r) (n+2) - iterDiff k (kern r) n) := by
  have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
  have hk' : (k:ℚ) ≤ r := by exact_mod_cast hk
  have ha := mul_nonneg (sub_nonneg.mpr hk') (kernel_nonneg hr hk (n+1))
  have hb := mul_nonneg (show 0 ≤ (2:ℚ)*r-k-1 by linarith) (kernel_nonneg hr hk n)
  linarith only [(iter_law hr k).step n, ha, hb]

lemma kernel_le_conv {r k : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (q : ℕ → ℚ) (hq0 : q 0 = 1) (hq : ∀ n, 0 ≤ q n) (n : ℕ) :
    iterDiff k (kern r) n ≤ iterDiff k (conv (kern r) q) n := by
  rw [iter_conv_left, conv, sum_range_succ, Nat.sub_self, hq0, mul_one]
  exact le_add_of_nonneg_left (sum_nonneg
    (fun i _ => mul_nonneg (kernel_nonneg hr hk i) (hq _)))

end Differential
