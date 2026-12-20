import CritSystem
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced up/down words

A walk records the order in which the operators are applied, starting at
rank `n`. The rightmost letter is applied first. Illegal downward steps are
excluded by the type. Each downward step appends a linear height factor.
The proof of the operator formula works integrally, by comparing both
sides after raising to a rank reached by the walk.
-/

noncomputable section
namespace Critical
open Polynomial

/-- A legal word taking rank `n` to rank `m`. A balanced word has `m = n`. -/
inductive Walk (n : ℕ) : ℕ → Type
  | done : Walk n n
  | up {m : ℕ} : Walk n m → Walk n (m + 1)
  | down {m : ℕ} : Walk n (m + 1) → Walk n m

namespace Walk

variable {n m r : ℕ}

def downs : {m : ℕ} → Walk n m → ℕ
  | _, .done => 0
  | _, .up p => p.downs
  | _, .down p => p.downs + 1

def length : {m : ℕ} → Walk n m → ℕ
  | _, .done => 0
  | _, .up p => p.length + 1
  | _, .down p => p.length + 1

theorem length_eq (p : Walk n m) : p.length + n = 2 * p.downs + m := by
  induction p <;> simp only [length, downs] <;> omega

theorem balanced_length (p : Walk n n) : p.length = 2 * p.downs :=
  Nat.add_right_cancel p.length_eq

/-- The factor recorded at a down step from rank `m+1` has height `m+1-n`. -/
def poly (r : ℕ) : {m : ℕ} → Walk n m → ℤ[X]
  | _, .done => 1
  | _, .up p => p.poly r
  | m, .down p => p.poly r * (X + C ((r : ℤ) * ((m : ℤ) + 1 - n)))

theorem monic (p : Walk n m) (r : ℕ) : (p.poly r).Monic := by
  induction p with
  | done => exact monic_one
  | up _ ih => exact ih
  | down _ ih => exact ih.mul (monic_X_add_C _)

@[simp] theorem natDegree_poly (p : Walk n m) (r : ℕ) : (p.poly r).natDegree = p.downs := by
  induction p with
  | done => exact natDegree_one
  | up _ ih => exact ih
  | down p ih =>
    rw [poly, (p.monic r).natDegree_mul (monic_X_add_C _), natDegree_X_add_C, ih, downs]

theorem map_poly_of_dvd (p : Walk n m) {q : ℕ} (h : q ∣ r) :
    Polynomial.map (Int.castRingHom (ZMod q)) (p.poly r) = X ^ p.downs := by
  induction p with
  | done => simp [poly, downs]
  | up _ ih => exact ih
  | down p ih =>
    have hz : (r : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff r q).mpr h
    rw [poly, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
      _root_.map_mul, map_natCast, hz, zero_mul, _root_.map_zero, add_zero,
      Polynomial.map_X, ih, downs, pow_succ]

theorem eval_down (p : Walk n (m+1)) (r j : ℕ) :
    (p.down.poly r).eval ((r : ℤ) * j) =
      (p.poly r).eval ((r : ℤ) * j) * ((r : ℤ) * ((m : ℤ) + 1 + j - n)) := by
  simp only [poly, eval_mul, eval_add, eval_X, eval_C]
  ring

/-- On lowering the starting rank, the first step that would go below
zero already contributes a zero factor. -/
theorem eval_vanish (p : Walk n m) (r j : ℕ) (hj : m + j < n) :
    (p.poly r).eval ((r : ℤ) * j) = 0 := by
  induction p with
  | done => omega
  | up p ih => exact ih (by omega)
  | @down m p ih =>
    rw [eval_down]
    by_cases h : m + 1 + j < n
    · rw [ih h, zero_mul]
    · rw [show (m : ℤ) + 1 + j - n = 0 from by omega, mul_zero, mul_zero]

theorem eval_nonneg (p : Walk n m) (r j : ℕ) :
    0 ≤ (p.poly r).eval ((r : ℤ) * j) := by
  induction p with
  | done => simp [poly]
  | up p ih => exact ih
  | @down m p ih =>
    rw [eval_down]
    by_cases h : m + 1 + j < n
    · rw [p.eval_vanish r j h, zero_mul]
    · exact mul_nonneg ih (mul_nonneg (Int.natCast_nonneg _) (by omega))

theorem eval_top_pos (p : Walk n m) (hr : 0 < r) :
    0 < (p.poly r).eval ((r : ℤ) * n) := by
  induction p with
  | done => simp [poly]
  | up p ih => exact ih
  | down p ih =>
    rw [eval_down]
    exact mul_pos ih (mul_pos (by omega) (by omega))

theorem strict_top (p : Walk n m) (hr : 0 < r) (hp : 0 < p.downs) (j : ℕ) (hj : j < n) :
    (p.poly r).eval ((r : ℤ) * j) < (p.poly r).eval ((r : ℤ) * n) := by
  induction p with
  | done => simp [downs] at hp
  | up p ih => exact ih hp
  | @down m p ih =>
    have hle : (p.poly r).eval ((r : ℤ) * j) ≤ (p.poly r).eval ((r : ℤ) * n) := by
      by_cases h : 0 < p.downs
      · exact (ih h).le
      · have hconst : p.poly r = 1 :=
          (p.monic r).natDegree_eq_zero_iff_eq_one.mp (by rw [natDegree_poly]; omega)
        rw [hconst, eval_one, eval_one]
    rw [eval_down, eval_down]
    by_cases h : m + 1 + j < n
    · rw [p.eval_vanish r j h, zero_mul]
      exact mul_pos (p.eval_top_pos hr) (mul_pos (by omega) (by omega))
    · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle
        (mul_nonneg (Int.natCast_nonneg _) (by omega)))
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by omega) (by omega))
        (p.eval_top_pos hr)

end Walk
end Critical
