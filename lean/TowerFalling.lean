import TowerWalk
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! # Falling powers, rising powers, and boundary coefficients -/

noncomputable section
namespace Critical
open Polynomial

/-- The polynomial for `U^k D^k`. -/
def falling (r k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range k, (X - C ((r : ℤ) * j))

/-- The polynomial for `D^k U^k`. -/
def rising (r k : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range k, (X + C ((r : ℤ) * ((j : ℤ)+1)))

def risingCoeff (k i : ℕ) : ℕ := (Nat.choose k i)^2 * (k-i).factorial

def boundaryGcd (n : ℕ) (c : ℕ → ℕ) : ℕ :=
  Nat.gcd ((Finset.Ico 1 (n-1)).gcd c) (c (n-1)+1)

@[simp] theorem falling_zero (r : ℕ) : falling r 0 = 1 := by simp [falling]
@[simp] theorem rising_zero (r : ℕ) : rising r 0 = 1 := by simp [rising]

theorem falling_succ (r k : ℕ) :
    falling r (k+1) = falling r k * (X - C ((r : ℤ) * k)) :=
  Finset.prod_range_succ _ _

theorem rising_succ (r k : ℕ) :
    rising r (k+1) = rising r k * (X + C ((r : ℤ) * ((k : ℤ)+1))) :=
  Finset.prod_range_succ _ _

end Critical
