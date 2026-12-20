import TowerNormal
import Mathlib.Data.Nat.Prime.Basic

/-! # Normal coefficients of the rising word and the exceptional boundary -/

noncomputable section
namespace Critical
open Polynomial

theorem risingCoeff_step (k i : ℕ) :
    risingCoeff (k+1) i = nextCoeff 1 k 0 (risingCoeff k) i := by
  cases i with
  | zero => simp [risingCoeff, nextCoeff, shiftCoeff, Nat.factorial_succ]
  | succ i =>
    rw [nextCoeff, shiftCoeff, risingCoeff, risingCoeff, risingCoeff,
        Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, one_mul, Nat.sub_zero]
    by_cases hi : i < k
    · have hf : (k-i).factorial = (k-i) * (k-(i+1)).factorial := by
        have hz : k-i = k-(i+1)+1 := by omega
        rw [hz, Nat.factorial_succ]
      rw [hf]
      let a := k.choose i
      let b := k.choose (i+1)
      let z := (k-(i+1)).factorial
      have hh : a * (k-i) = b * (i+1) := (Nat.choose_succ_right_eq k i).symm
      calc
        _ = (a^2 * (k-i) + 2 * (a * (k-i)) * b + (k-i) * b^2) * z := by
          dsimp [a,b,z]
          ring
        _ = a^2 * ((k-i) * z) + (k-i + 2 * (i+1)) * (b^2 * z) := by
          rw [hh]
          ring
        _ = _ := by rw [show k-i + 2 * (i+1) = k+1+(i+1) by omega]
    · simp [Nat.choose_eq_zero_of_lt (show k < i+1 by omega)]

@[simp] theorem risingCoeff_self (k : ℕ) : risingCoeff k k = 1 := by
  simp [risingCoeff]

theorem risingCoeff_above {k i : ℕ} (h : k < i) : risingCoeff k i = 0 := by
  simp [risingCoeff, Nat.choose_eq_zero_of_lt h]

theorem rising_eq_sum (k : ℕ) :
    rising 1 k = ∑ i ∈ Finset.range (k+1), C (risingCoeff k i : ℤ) * falling 1 i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := normal_step 1 k 0 k (risingCoeff k) (fun i hi =>
      ⟨Nat.zero_le _, le_of_not_gt (fun hl => hi (risingCoeff_above hl))⟩)
    rw [Nat.cast_zero, sub_zero] at h
    rw [rising_succ, ih, h]
    exact Finset.sum_congr rfl fun i _ => by rw [risingCoeff_step k i]

theorem risingCoeff_penultimate (k : ℕ) (hk : 1 ≤ k) :
    risingCoeff k (k-1) = k^2 := by
  rw [risingCoeff, Nat.choose_symm hk, Nat.choose_one_right,
    show k-(k-1) = 1 from by omega, Nat.factorial_one, mul_one]

theorem risingCoeff_prev (k : ℕ) (hk : 2 ≤ k) :
    risingCoeff k (k-2) * 2 = (k*(k-1))^2 := by
  have hc : k.choose 2 * 2 = k * (k-1) := by
    simpa using Nat.choose_succ_right_eq k 1
  rw [risingCoeff, Nat.choose_symm hk, show k-(k-2) = 2 by omega,
    show Nat.factorial 2 = 2 by decide, ← hc]
  ring

theorem rising_boundary_two : boundaryGcd 2 (risingCoeff 2) = 5 := by
  rw [boundaryGcd, risingCoeff_penultimate _ (by decide)]
  decide

/-- At odd rank all the boundary coefficients are even. -/
theorem rising_boundary_even (k : ℕ) (hk : 2 ≤ k) (ho : ¬ Even k) :
    2 ∣ boundaryGcd k (risingCoeff k) := by
  unfold boundaryGcd
  apply Nat.dvd_gcd
  · apply Finset.dvd_gcd
    intro i hi
    have := Finset.mem_Ico.mp hi
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by omega)) _
  · rw [risingCoeff_penultimate _ (by omega), ← even_iff_two_dvd]
    have ho' : ¬ Even (k^2) := fun h => ho (Nat.even_pow.mp h).1
    rw [Nat.even_iff] at ho' ⊢
    omega

/-- The last two coefficients already give coprimality for even ranks
at least four. The calculation uses only integer divisibility. -/
theorem rising_pair_coprime (k : ℕ) (hk : 4 ≤ k) (he : Even k) :
    Nat.Coprime (k^2+1) (risingCoeff k (k-2)) := by
  let g := Nat.gcd (k^2+1) (risingCoeff k (k-2))
  have hlast : g ∣ k^2+1 := Nat.gcd_dvd_left _ _
  have hprev : g ∣ risingCoeff k (k-2) := Nat.gcd_dvd_right _ _
  have eq : risingCoeff k (k-2) * 2 + 2*k*(k^2+1) = k^2*(k^2+1) + 2*k := by
    rw [risingCoeff_prev _ (by omega)]
    cases k with
    | zero => omega
    | succ k => rw [Nat.succ_sub_one]; ring
  have h2k : g ∣ 2*k := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hlast (k^2))).mpr
    rw [← eq]
    exact dvd_add (dvd_mul_of_dvd_left hprev _) (dvd_mul_of_dvd_right hlast _)
  have h2 : g ∣ 2 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h2k k)).mpr
    rw [show 2*k*k+2 = 2*(k^2+1) by ring]
    exact dvd_mul_of_dvd_right hlast _
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h|h
  · exact h
  · rw [h] at hlast
    have hd := even_iff_two_dvd.mp (he.pow_of_ne_zero (n := 2) (by decide))
    exact (Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hlast)).elim

theorem rising_boundary_coprime (k : ℕ) (hk : 4 ≤ k) (he : Even k) :
    boundaryGcd k (risingCoeff k) = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← (rising_pair_coprime k hk he).gcd_eq_one]
  apply Nat.dvd_gcd
  · unfold boundaryGcd
    rw [risingCoeff_penultimate _ (by omega)]
    exact Nat.gcd_dvd_right _ _
  · unfold boundaryGcd
    exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_Ico.mpr (by omega)))

theorem rising_boundaryGcd_eq_one_iff (k : ℕ) (hk : 2 ≤ k) :
    boundaryGcd k (risingCoeff k) = 1 ↔ Even k ∧ k ≠ 2 := by
  constructor
  · intro h
    constructor
    · by_contra ho
      exact Nat.prime_two.not_dvd_one (h ▸ rising_boundary_even k hk ho)
    · intro he
      subst k
      rw [rising_boundary_two] at h
      contradiction
  · rintro ⟨he,hne⟩
    exact rising_boundary_coprime k (by rw [Nat.even_iff] at he; omega) he

end Critical
