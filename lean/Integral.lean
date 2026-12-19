import Main

/-!
# The sharp linear estimate for integer rank sequences

For the explicit kernel, two successive terms in the same parity class
grow by at least one after the fifth term. Rounding up yields the optimal
slope 1/2 for a universal lower bound of the form c (n - 1).
-/
namespace Differential
open Finset

private lemma parity_lower (f : ℕ → ℚ) (hz : f 0 = 1)
    (hn : ∀ n, 0 ≤ f n)
    (hs : ∀ n : ℕ, 2 * ∑ i ∈ range n, f i ≤ ((n:ℚ)+2)*(f (n+2)-f n)) :
    ∀ n : ℕ, ((n/2 : ℕ):ℚ) - 1 < f n := by
  have hf1 := hn 1
  have hf2 : 1 ≤ f 2 := by
    have h := hs 0
    norm_num [hz] at h
    linarith
  have hf3 : 2/3 ≤ f 3 := by
    have h := hs 1
    norm_num [hz] at h
    linarith
  have hf4 : 3/2 ≤ f 4 := by
    have h := hs 2
    norm_num [sum_range_succ, hz] at h
    linarith
  have hf5 : 22/15 ≤ f 5 := by
    have h := hs 3
    norm_num [sum_range_succ, hz] at h
    linarith
  have hf6 : 43/18 ≤ f 6 := by
    have h := hs 4
    norm_num [sum_range_succ, hz] at h
    linarith
  have hmono (i : ℕ) : f i ≤ f (i+2) := by
    have hsum : 0 ≤ ∑ j ∈ range i, f j := sum_nonneg (fun j _ => hn j)
    apply le_of_mul_le_mul_left _ (show 0 < (i:ℚ)+2 by positivity)
    linarith only [hs i, hsum]
  have hhalf : ∀ i, 2 ≤ i → 1/2 ≤ f i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      match i with
      | 0 | 1 => omega
      | 2 | 3 => linarith
      | j+4 => exact le_trans (ih (j+2) (by omega) (by omega)) (hmono (j+2))
  have hsum : ∀ i : ℕ, 5 ≤ i → (i:ℚ)+2 ≤ 2 * ∑ j ∈ range i, f j := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      norm_num [sum_range_succ, hz]
      linarith
    | succ i hi ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, hhalf i (by omega)]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => norm_num [hz] <;> linarith
    | j+7 =>
      have hi : 5 ≤ j+5 := by omega
      have hg : f (j+5) + 1 ≤ f (j+7) := by
        apply le_of_mul_le_mul_left _ (show 0 < ((j+5:ℕ):ℚ)+2 by positivity)
        linarith only [hs (j+5), hsum (j+5) hi]
      rw [show (j+7)/2 = (j+5)/2+1 by omega, Nat.cast_add_one]
      linarith only [ih (j+5) (by omega), hg]

private lemma integer_differences (p : ℕ → ℕ) (k n : ℕ) :
    ∃ z : ℤ, iterDiff k (fun i => (p i:ℚ)) n = z := by
  induction k generalizing n with
  | zero =>
    refine ⟨p n, ?_⟩
    simp [iterDiff]
  | succ k ih =>
    have hstep : iterDiff (k+1) (fun i => (p i:ℚ)) =
        diff (iterDiff k (fun i => (p i:ℚ))) := by
      unfold iterDiff
      rw [Function.iterate_succ_apply']
    rw [hstep]
    cases n with
    | zero => exact ih 0
    | succ n =>
      obtain ⟨a,ha⟩ := ih (n+1)
      obtain ⟨b,hb⟩ := ih n
      exact ⟨a-b, by rw [diff_succ, ha, hb, Int.cast_sub]⟩

variable {r : ℕ} {p : ℕ → ℕ} (hr : 0 < r) (hp : p 0 = 1)
  (A : ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ)
  (h01 : ∀ n i j, A n i j = 0 ∨ A n i j = 1)
  (h0 : ∀ i j, (∑ w, A 0 w i * A 0 w j) = if i = j then (r : ℚ) else 0)
  (hS : ∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
    (∑ v, A n i v * A n j v) + if i = j then (r : ℚ) else 0)

include hr hp h01 h0 hS

theorem rank_floor_bound {k : ℕ} (hk : k ≤ r) (n : ℕ) :
    ((n / 2 : ℕ):ℚ) ≤ iterDiff k (fun i => (p i:ℚ)) n := by
  obtain ⟨q, hq0, hq, hfac⟩ := factorization hr (Incidence.system A h01 h0 hS hp)
  change (fun m => Incidence.pair p m (Incidence.ones p m) (Incidence.ones p m)) =
    conv (kern r) q at hfac
  simp_rw [Incidence.norm_ones] at hfac
  let f := iterDiff k (kern r)
  have hf0 : f 0 = 1 := by
    unfold f iterDiff
    clear hk
    induction k with
    | zero => simp [kern, weight_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih
  have hstep (m : ℕ) :
      2 * ∑ i ∈ range m, f i ≤ ((m:ℚ)+2)*(f (m+2)-f m) := by
    refine le_trans ?_ (kernel_two_step hr hk m)
    have hsum : 0 ≤ ∑ i ∈ range m, f i := sum_nonneg (fun i _ => kernel_nonneg hr hk i)
    have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
    exact mul_le_mul_of_nonneg_right (by linarith) hsum
  have hlt := lt_of_lt_of_le (parity_lower f hf0 (kernel_nonneg hr hk) hstep n)
    (kernel_le_conv hr hk q hq0 hq n)
  rw [← hfac] at hlt
  obtain ⟨z,hz⟩ := integer_differences p k n
  rw [hz] at hlt ⊢
  have hi : ((n/2:ℕ):ℤ)-1 < z := by exact_mod_cast hlt
  have hzle : ((n / 2 : ℕ) : ℤ) ≤ z := by omega
  simpa only [Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr hzle

/-- In particular the gap after rank n is at least floor((n+1)/2). -/
theorem rank_gap_floor (n : ℕ) : p n + (n+1)/2 ≤ p (n+1) := by
  have h := rank_floor_bound hr hp A h01 h0 hS (k:=1) hr (n+1)
  change (((n+1)/2 : ℕ):ℚ) ≤ (p (n+1):ℚ) - p n at h
  have ht : (p n:ℚ) + (( (n+1)/2 : ℕ):ℚ) ≤ p (n+1) := by linarith
  exact_mod_cast ht

end Differential
