import Defs
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Module

/-! The commutator, adjointness and the degree relation on rank sums. -/
namespace Differential

/-- A convenient algebraic interface to the incidence maps of a differential poset.
The n-th pairing only looks at rank n, so it need not be positive definite. -/
structure System (r : ℕ) (W : Type) [AddCommGroup W] [Module ℚ W] where
  U : Module.End ℚ W
  D : Module.End ℚ W
  F : ℕ → W
  B : ℕ → W →ₗ[ℚ] W →ₗ[ℚ] ℚ
  comm (x : W) : D (U x) = U (D x) + (r : ℚ) • x
  adj (n : ℕ) (x y : W) : B (n+1) (U x) y = B n x (D y)
  symm (n : ℕ) (x y : W) : B n x y = B n y x
  pos (n : ℕ) (x : W) : 0 ≤ B n x x
  base : B 0 (F 0) (F 0) = 1
  down_zero : D (F 0) = 0
  down_one : D (F 1) = (r : ℚ) • F 0
  down_succ (n : ℕ) : D (F (n+2)) = (r : ℚ) • F (n+1) + U (F n)

end Differential
