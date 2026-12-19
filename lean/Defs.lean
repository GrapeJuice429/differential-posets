import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Basic rational sequences used in the rank argument. -/
namespace Differential

def weights (r : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n+2 => (weights r (n+1) + weights r n / (r : ℚ)) / ((n : ℚ) + 2)

def kern (r n : ℕ) : ℚ := (r : ℚ)^n * (n.factorial : ℚ) * (weights r n)^2

def conv (f g : ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range (n+1), f i * g (n-i)

def diff (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n+1 => f (n+1) - f n

def iterDiff (k : ℕ) (f : ℕ → ℚ) := (diff^[k]) f

/- Explicit equations keep private matcher declarations local to this file. -/
theorem weight_zero (r : ℕ) : weights r 0 = 1 := rfl
theorem weight_one (r : ℕ) : weights r 1 = 1 := rfl
theorem weight_step (r n : ℕ) :
  weights r (n+2) = (weights r (n+1) + weights r n / (r : ℚ)) / ((n : ℚ) + 2) := rfl
theorem diff_zero (f : ℕ → ℚ) : diff f 0 = f 0 := rfl
theorem diff_succ (f : ℕ → ℚ) (n : ℕ) : diff f (n+1) = f (n+1) - f n := rfl
end Differential
