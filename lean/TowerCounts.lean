import TowerSeries
import TowerBoundary
import Mathlib.Tactic.IntervalCases

/-! # The low ranks used in the numerical examples -/

noncomputable section
namespace Critical.Young
open Finset PowerSeries
open scoped Classical

/-- A bounded recursion for one-color partitions, with fuel m+n. -/
def countAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => if n = 0 then 1 else 0
  | _+1, 0, n => if n = 0 then 1 else 0
  | k+1, m+1, n => countAux k m n +
      if m+1 ≤ n then countAux k (m+1) (n-(m+1)) else 0

theorem countAux_eq (k m n : ℕ) (h : m+n ≤ k) :
    count (fun _ : Fin 1 => m) n = countAux k m n := by
  induction k generalizing m n with
  | zero =>
    rw [show m = 0 from by omega,count_zero,countAux]
  | succ k ih =>
    cases m with
    | zero => rw [count_zero,countAux]
    | succ m =>
      have he : widen (fun _ : Fin 1 => m) 0 = fun _ => m+1 := by
        funext j
        rw [Subsingleton.elim j 0,widen_self]
      have h := count_widen (fun _ : Fin 1 => m) 0 n
      rw [he] at h
      rw [h,countAux,ih _ _ (by omega)]
      split
      · rw [ih _ _ (by omega)]
      rfl

theorem ranks_one_count (n : ℕ) : ranks 1 n = countAux (n+n) n n := by
  rw [← countAux_eq _ _ _ le_rfl,count_stable _ (fun _ => le_rfl)]

theorem ranks_small : ∀ n ≤ 7, ranks 1 n = [1,1,2,3,5,7,11,15].getD n 0 := by
  intro n hn
  rw [ranks_one_count]
  interval_cases n <;> decide

theorem ranks_two (c : ℕ) : ranks c 2 = 2*c + c.choose 2 := by
  let A := ∏ k ∈ Finset.range 2, geometric k
  have he (c i : ℕ) (hi : i ≤ 2) : coeff i (A ^ c) = (ranks c i : ℚ) := by
    unfold A
    rw [← prod_pow]
    exact coeff_finite _ _ _ hi
  have h₀ : coeff 0 A = 1 := by simpa using he 1 0 (by decide)
  have h₁ : coeff 1 A = 1 := by simpa using he 1 1 (by decide)
  have h₂ : coeff 2 A = 2 := by simpa using he 1 2 (by decide)
  induction c with
  | zero =>
    have h := he 0 2 le_rfl
    simp [PowerSeries.coeff_one] at h
    simpa using h.symm
  | succ c ih =>
    apply Nat.cast_injective (R := ℚ)
    rw [← he _ _ le_rfl,pow_succ,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h₂' := he c 2 le_rfl
    rw [ih] at h₂'
    norm_num [Finset.sum_range_succ,he c 0 (by decide),he c 1 (by decide),h₂',
      h₀,h₁,h₂,Nat.choose_succ_succ]
    ring

theorem ranks_eleven_two : ranks 11 2 = 77 := by rw [ranks_two]; decide

end Critical.Young
