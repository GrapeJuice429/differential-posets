import TowerNormal
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The minimum height and the normal coefficients

For positive parameter the nonzero normal coefficients occupy the entire
interval from the depth of the walk to the number of downward steps.
This includes walks which pass above their initial level before descending.
-/
noncomputable section
namespace Critical.Walk
open Polynomial

variable {m n r : ℕ}

/-- The negative of the lowest relative height visited. -/
def depth : {m : ℕ} → Walk n m → ℕ
  | _, .done => 0
  | _, .up p => p.depth
  | m, .down p => max p.depth (n-m)

/-- The walk can be started at any rank at least its depth. -/
theorem depth_bound (p : Walk n m) :
    n ≤ m+p.depth ∧ p.depth ≤ n ∧ p.depth ≤ p.downs := by
  induction p <;> simp only [depth,downs] <;> omega

theorem eval_zero_iff (p : Walk n m) (hr : 0 < r) (j : ℕ) :
    (p.poly r).eval ((r : ℤ) * j) = 0 ↔ j < p.depth := by
  induction p with
  | done => simp [poly,depth]
  | up p ih => exact ih
  | @down m p ih =>
    rw [eval_down,mul_eq_zero,ih,mul_eq_zero,depth]
    have := p.depth_bound
    omega

theorem eval_pos_iff (p : Walk n m) (hr : 0 < r) (j : ℕ) :
    0 < (p.poly r).eval ((r : ℤ) * j) ↔ p.depth ≤ j := by
  have := p.eval_zero_iff hr j
  have := p.eval_nonneg r j
  omega

/-- Explicitly count all nonnegative contraction terms. -/
def coefficients (r : ℕ) : {m : ℕ} → Walk n m → ℕ → ℕ
  | _, .done => fun i => if i = 0 then 1 else 0
  | _, .up p => p.coefficients r
  | m, .down p => nextCoeff r m n (p.coefficients r)

theorem support (p : Walk n m) (hr : 0 < r) (i : ℕ) :
    0 < p.coefficients r i ↔ p.depth ≤ i ∧ i ≤ p.downs := by
  induction p generalizing i with
  | done => by_cases h : i = 0 <;> simp [h,coefficients,depth,downs]
  | up _ ih => exact ih i
  | @down m p ih =>
    have hb := p.depth_bound
    have sh : 0 < shiftCoeff (p.coefficients r) i ↔ p.depth < i ∧ i ≤ p.downs+1 := by
      cases i with
      | zero => simp [shiftCoeff]
      | succ i => rw [shiftCoeff,ih]; omega
    rw [coefficients,depth,downs,nextCoeff,Nat.add_pos_iff_pos_or_pos,sh,
      Nat.pos_iff_ne_zero,mul_ne_zero_iff,mul_ne_zero_iff,← Nat.pos_iff_ne_zero (n := p.coefficients r i),ih]
    omega

theorem leading (p : Walk n m) (hr : 0 < r) : p.coefficients r p.downs = 1 := by
  induction p with
  | done => simp [coefficients,downs]
  | up _ ih => exact ih
  | @down m p ih =>
    have hz : p.coefficients r (p.downs+1) = 0 :=
      Nat.eq_zero_of_not_pos fun h => Nat.not_succ_le_self _ ((p.support hr _).mp h).2
    simp [coefficients,downs,nextCoeff,shiftCoeff,hz,ih]

theorem expansion (p : Walk n m) (hr : 0 < r) :
    p.poly r = ∑ i ∈ Finset.range (p.downs+1), C (p.coefficients r i : ℤ) * falling r i := by
  induction p with
  | done => simp [poly,coefficients,downs]
  | up _ ih => exact ih
  | @down m p ih =>
    rw [poly,ih,coefficients,downs]
    apply normal_step
    intro i h
    have := (p.support hr i).mp (Nat.pos_of_ne_zero h)
    have := p.depth_bound
    omega

theorem least (p : Walk n m) (hr : 0 < r) :
    IsLeast {i | p.coefficients r i ≠ 0} p.depth := by
  refine ⟨((p.support hr _).mpr ⟨le_rfl,p.depth_bound.2.2⟩).ne',?_⟩
  exact fun i hi => ((p.support hr _).mp (Nat.pos_of_ne_zero hi)).1

theorem positive_index (p : Walk n n) (hn : 0 < n) (hr : 0 < r) (hp : 0 < p.downs) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ 0 < p.coefficients r i := by
  have := p.depth_bound
  exact ⟨max 1 p.depth,by omega,by omega,(p.support hr _).mpr (by omega)⟩

theorem linear_positive (p : Walk n m) (hr : 0 < r) (hp : 0 < p.downs) (hd : p.depth = 0) :
    0 < p.coefficients r 1 := (p.support hr _).mpr (by omega)


/-- A second realization of the same word, by multiplication by X and
r times formal differentiation on the integer polynomial ring. -/
def differential (r : ℕ) : {m : ℕ} → Walk n m → ℤ[X] → ℤ[X]
  | _, .done => id
  | _, .up p => fun f => X * p.differential r f
  | _, .down p => fun f => C (r : ℤ) * derivative (p.differential r f)

theorem on_monomial (p : Walk n m) (r j : ℕ) :
    p.differential r (X^j) = C ((p.poly r).eval ((r:ℤ)*j)) * X^(m+j-n) := by
  induction p with
  | done => simp [differential,poly]
  | @up m p ih =>
    simp only [differential,ih,poly]
    by_cases h : m+j < n
    · simp [p.eval_vanish r j h]
    · rw [show m+1+j-n = (m+j-n)+1 by omega,pow_succ]
      ring
  | @down m p ih =>
    simp only [differential,ih,eval_down,derivative_C_mul,derivative_X_pow]
    by_cases h : m+1+j < n
    · simp [p.eval_vanish r j h]
    · rw [Nat.cast_sub (by omega : n ≤ m+1+j),show m+1+j-n-1=m+j-n by omega]
      push_cast
      simp only [_root_.map_mul]
      ring

theorem balanced_monomial (p : Walk n n) (r j : ℕ) :
    p.differential r (X^j) = C ((p.poly r).eval ((r:ℤ)*j)) * X^j := by
  simpa using p.on_monomial r j

end Critical.Walk
