import Main

/-!
# A uniform exponential lower bound in the square root of the rank
If r n ≥ 5(t+r)² then every difference of order at most r is at least 5^t.
The proof works with the rational kernel alone, and uses the two-step
recurrence to improve a tail bound by a factor of five at each stage.
-/

namespace Differential
open Finset

private lemma tail_sum {f : ℕ → ℚ} {M : ℕ} {a : ℚ}
    (h0 : ∀ n, 0 ≤ f n) (h : ∀ n, M ≤ n → a ≤ f n) (d : ℕ) :
    (d:ℚ)*a ≤ ∑ i ∈ range (M+d), f i := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact sum_nonneg (fun i _ => h0 i)
  | succ d ih =>
    rw [← Nat.add_assoc, sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (h _ (by omega))

private lemma improve {f : ℕ → ℚ} {M r : ℕ} {a : ℚ}
    (h0 : ∀ n, 0 ≤ f n) (ha : 0 ≤ a) (h : ∀ n, M ≤ n → a ≤ f n)
    (hstep : ∀ n, 2 * (r:ℚ) * ∑ i ∈ range n, f i ≤
        ((n:ℚ)+2) * (f (n+2) - f n)) (d : ℕ) :
    (r:ℚ) * d * ((d:ℚ)-2) * a ≤ 2 * ((M:ℚ)+d) * (f (M+d)-a) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (h _ le_rfl))
    | 1 =>
      have ht := mul_nonneg (show 0 ≤ (2:ℚ) * (M+1) by positivity)
        (sub_nonneg.mpr (h (M+1) (by omega)))
      push_cast
      linarith only [ht, mul_nonneg (Nat.cast_nonneg (α := ℚ) r) ha]
    | i+2 =>
      have ht := hstep (M+i)
      have hs := mul_le_mul_of_nonneg_left (tail_sum h0 h i) (show 0 ≤ (2:ℚ)*r by positivity)
      rw [← Nat.add_assoc]
      push_cast at ht ⊢
      linarith only [h (M+i) (by omega), ih i (by omega), ht, hs]

private lemma threshold {s r M n : ℕ} (hr : 0 < r) (hs : r ≤ s)
    (hM : r*M ≤ 5*s^2+r) (hn : 5*(s+1)^2 ≤ r*n) :
    M ≤ n ∧ 8*(n:ℚ) ≤ (r:ℚ)*(n-M : ℕ)*((n-M : ℕ)-2 : ℚ) := by
  have hlt : r*M < r*n := by nlinarith
  have hmn : M ≤ n := le_of_lt (lt_of_mul_lt_mul_left' hlt)
  refine ⟨hmn, ?_⟩
  have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
  have hs' : (r:ℚ) ≤ s := by exact_mod_cast hs
  have hM' : (r:ℚ)*M ≤ 5*(s:ℚ)^2+r := by exact_mod_cast hM
  have hn' : 5*((s:ℚ)+1)^2 ≤ (r:ℚ)*n := by exact_mod_cast hn
  rw [Nat.cast_sub hmn]
  let x : ℚ := r * ((n:ℚ)-M)
  have hx : 9*(s:ℚ)+5 ≤ x := by unfold x; linarith only [hM', hn', hs']
  have hy : 7*(s:ℚ)-3 ≤ x-2*r-8 := by linarith only [hx, hs']
  have hprod := mul_le_mul hx hy (by linarith) (by linarith)
  have hsq : (1:ℚ) ≤ (s:ℚ)^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℚ) by positivity)
  unfold x at hprod
  linarith only [hprod, hM', hsq, hs']

private lemma kernel_growth {r k : ℕ} (hr : 0 < r) (hk : k ≤ r) (t n : ℕ)
    (hn : 5*(t+r)^2 ≤ r*n) :
    (5:ℚ)^t ≤ iterDiff k (kern r) n := by
  induction t generalizing n with
  | zero =>
    have ht : 5 ≤ n := by
      apply le_of_mul_le_mul_left _ hr
      nlinarith
    have ht' : (5:ℚ) ≤ n := by exact_mod_cast ht
    rw [pow_zero]
    linarith only [ht', kernel_linear hr hk (show 2 ≤ n by omega)]
  | succ t ih =>
    let s := t+r
    let M := 5*s^2/r+1
    have hM : 5*s^2 ≤ r*M ∧ r*M ≤ 5*s^2+r := by
      have hdiv := Nat.mod_add_div (5*s^2) r
      have hmod := Nat.mod_lt (5*s^2) hr
      unfold M
      rw [mul_add, mul_one]
      omega
    have hs : t+1+r = s+1 := by unfold s; omega
    rw [hs] at hn
    obtain ⟨hmn, hstep⟩ := threshold hr (show r ≤ s from Nat.le_add_left _ _) hM.2 hn
    have htail : ∀ i, M ≤ i → (5:ℚ)^t ≤ iterDiff k (kern r) i :=
      fun i hi => ih i (le_trans hM.1 (Nat.mul_le_mul_left r hi))
    have hb := improve (kernel_nonneg hr hk) (by positivity) htail
      (kernel_two_step hr hk) (n-M)
    rw [Nat.add_sub_of_le hmn, ← Nat.cast_add, Nat.add_sub_of_le hmn] at hb
    have hpos : 0 < (n:ℚ) := by
      have : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hmn
      positivity
    apply le_of_mul_le_mul_left _ hpos
    rw [pow_succ]
    linarith only [hb, mul_le_mul_of_nonneg_right hstep (show 0 ≤ (5:ℚ)^t by positivity)]

/-- Uniform exponential growth in √(rn), with a fully explicit threshold. -/
theorem rank_power_bound {r : ℕ} {p : ℕ → ℕ} (hr : 0 < r) (hp : p 0 = 1)
    (A : ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ)
    (h01 : ∀ n i j, A n i j = 0 ∨ A n i j = 1)
    (h0 : ∀ i j, (∑ w, A 0 w i * A 0 w j) = if i = j then (r : ℚ) else 0)
    (hS : ∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
      (∑ v, A n i v * A n j v) + if i = j then (r : ℚ) else 0)
    {k n t : ℕ} (hk : k ≤ r) (hn : 5*(t+r)^2 ≤ r*n) :
    (5:ℚ)^t ≤ iterDiff k (fun m => (p m:ℚ)) n := by
  obtain ⟨q, hq0, hq, hfac⟩ := factorization hr (Incidence.system A h01 h0 hS hp)
  change (fun m => Incidence.pair p m (Incidence.ones p m) (Incidence.ones p m)) =
    conv (kern r) q at hfac
  simp_rw [Incidence.norm_ones] at hfac
  rw [hfac]
  exact le_trans (kernel_growth hr hk t n hn) (kernel_le_conv hr hk q hq0 hq n)

end Differential
