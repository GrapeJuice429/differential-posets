import System
import Mathlib.Algebra.BigOperators.Fin

/-! Fast finite certificates for incidence matrices. Each binary row is stored as
a natural number. The auxiliary column data are checked against all the rows. -/

namespace Differential.Masks

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

lemma allBelow_of {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) :
    ∀ i : Fin n, f i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.val < n
    · exact ih h.2 ⟨i.val,hi⟩
    · rw [show i.val = n from by omega]; exact h.1

def bit (x k : ℕ) : Bool := (x >>> k) % 2 == 1

lemma bit_eq (x k : ℕ) : bit x k = x.testBit k := by
  apply Bool.eq_iff_iff.mpr
  simp [bit, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => if x == 0 then 0 else (x % 2) + count n (x >>> 1)

def value (x i : ℕ) : ℚ := if bit x i then 1 else 0

lemma count_eq (n x : ℕ) : (count n x:ℚ) = ∑ i : Fin n, value x i := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    by_cases hx : x = 0
    · subst x; simp [count, value, bit_eq]
    rw [count, if_neg (by simpa using hx), Nat.cast_add, ih, Fin.sum_univ_succ]
    congr 1
    · simp only [value, Fin.val_zero, bit_eq, Nat.testBit_zero, decide_eq_true_eq]
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [value, bit_eq, Nat.testBit_shiftRight, Fin.val_succ, Nat.add_comm 1]

lemma gram_eq (n a b : ℕ) : (count n (a &&& b):ℚ) =
    ∑ i : Fin n, value a i * value b i := by
  rw [count_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [value, bit_eq, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> simp

def row (width code i : ℕ) := (code >>> (i*width)) % (1 <<< width)

def mat {m n : ℕ} (a : ℕ) (i : Fin m) (j : Fin n) : ℚ :=
  value (row n a i) j

def rowTest (n m a : ℕ) :=
  allBelow (fun i => 0 < count n (row n a i)) m

def transTest (n m a a' : ℕ) :=
  allBelow (fun i => allBelow (fun j => bit (row n a i) j == bit (row m a' j) i) n) m

def stepTest (r l n m a b' : ℕ) :=
  allBelow (fun i => allBelow (fun j =>
    count m (row m b' i &&& row m b' j) ==
    (count l (row l a i &&& row l a j) + (if i == j then r else 0))) n) n

theorem mat_binary {n m : ℕ} (a : ℕ) (i : Fin m) (j : Fin n) :
    mat a i j = 0 ∨ mat a i j = 1 := by
  unfold mat value
  split <;> simp

theorem mat_rows {n m a : ℕ} (h : rowTest n m a = true) :
    ∀ i : Fin m, ∃ j : Fin n, mat a i j = 1 := by
  intro i
  have hp : 0 < count n (row n a i) := by simpa using allBelow_of h i
  by_contra! hn
  have he : (count n (row n a i):ℚ) = 0 := by
    rw [count_eq]
    exact Finset.sum_eq_zero fun j _ => (mat_binary a i j).resolve_right (hn j)
  have : count n (row n a i) = 0 := by exact_mod_cast he
  omega

theorem mat_trans {n m a a' : ℕ} (h : transTest n m a a' = true) (i : Fin m) (j : Fin n) :
    mat a i j = mat a' j i := by
  have h' := allBelow_of (allBelow_of h i) j
  unfold mat value
  rw [beq_iff_eq.mp h']

theorem mat_step {r l n m a b b' : ℕ}
    (ht : transTest n m b b' = true) (h : stepTest r l n m a b' = true) (i j : Fin n) :
    (∑ w : Fin m, mat b w i * mat b w j) =
    (∑ v : Fin l, mat a i v * mat a j v) + if i=j then (r:ℚ) else 0 := by
  have h' := beq_iff_eq.mp (allBelow_of (allBelow_of h i) j)
  have ht' := congrArg (Nat.cast : ℕ → ℚ) h'
  rw [Nat.cast_add, gram_eq, gram_eq] at ht'
  simp_rw [mat_trans ht]
  simpa only [mat, beq_iff_eq, Fin.val_inj, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using ht'

end Differential.Masks
