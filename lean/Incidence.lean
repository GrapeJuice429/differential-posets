import System
import Positive

/-!
# From ordinary incidence matrices to the operator identities

Each row of A n is indexed by rank n+1, each column by rank n.
We work with the product of the rank spaces. All sums appearing in a fixed
coordinate or in a rank pairing are finite.
-/

namespace Differential.Incidence
open Finset

/-- The adjacent incidence matrices, with rows in the higher rank. -/
abbrev Matrices (p : ℕ → ℕ) := ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ

/-- A vector assigns a rational number to each vertex. -/
abbrev Vectors (p : ℕ → ℕ) := ∀ n : ℕ, Fin (p n) → ℚ

variable {r : ℕ} {p : ℕ → ℕ}

private lemma mul_sumQ {ι : Type} [Fintype ι] (a : ℚ) (f : ι → ℚ) :
    a * ∑ i, f i = ∑ i, a * f i := by
  simpa only [smul_eq_mul] using (smul_sum (r := a) (s := univ) (f := f))

private lemma sum_mulQ {ι : Type} [Fintype ι] (f : ι → ℚ) (a : ℚ) :
    (∑ i, f i) * a = ∑ i, f i * a := by
  rw [mul_comm, mul_sumQ]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private def upFn (A : Matrices p) (x : Vectors p) : Vectors p
  | 0, _ => 0
  | n+1, i => ∑ j, A n i j * x n j

private def downFn (A : Matrices p) (x : Vectors p) : Vectors p :=
  fun n i => ∑ j, A n j i * x (n+1) j

/-- Raising operator, with zero at the bottom. -/
def up (A : Matrices p) : Module.End ℚ (Vectors p) where
  toFun := upFn A
  map_add' := by
    intro x y
    funext n i
    cases n <;> simp [upFn, mul_add, sum_add_distrib]
  map_smul' := by
    intro c x
    funext n i
    cases n <;> simp [upFn, mul_sumQ, mul_left_comm]

/-- Lowering operator using the transposed incidence matrices. -/
def down (A : Matrices p) : Module.End ℚ (Vectors p) where
  toFun := downFn A
  map_add' := by
    intro x y
    funext n i
    simp [downFn, mul_add, sum_add_distrib]
  map_smul' := by
    intro c x
    funext n i
    simp [downFn, mul_sumQ, mul_left_comm]

/-- The vector supported on rank n with all its indicated entries equal to one. -/
def ones (p : ℕ → ℕ) (n : ℕ) : Vectors p :=
  fun m _ => if m = n then 1 else 0

/-- Dot product restricted to one rank. -/
def pair (p : ℕ → ℕ) (n : ℕ) : Vectors p →ₗ[ℚ] Vectors p →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun (x y : Vectors p) => ∑ i, x n i * y n i)
    (by intro x x' y; simp [add_mul, sum_add_distrib])
    (by intro c x y; simp [mul_assoc, mul_sumQ])
    (by intro x y y'; simp [mul_add, sum_add_distrib])
    (by intro c x y; simp [mul_sumQ, mul_left_comm])

lemma norm_ones (p : ℕ → ℕ) (n : ℕ) :
    pair p n (ones p n) (ones p n) = (p n : ℚ) := by
  change (∑ i, ones p n n i * ones p n n i) = (p n : ℚ)
  simp [ones]

private lemma adjoint (A : Matrices p) (n : ℕ) (x y : Vectors p) :
    pair p (n+1) (up A x) y = pair p n x (down A y) := by
  change ∑ i, (∑ j, A n i j * x n j) * y (n+1) i =
    ∑ j, x n j * ∑ i, A n i j * y (n+1) i
  simp_rw [sum_mulQ, mul_sumQ]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma gram {α β : Type} [Fintype α] [Fintype β]
    (a : α → β → ℚ) (x : β → ℚ) (i : β) :
    (∑ w, a w i * ∑ j, a w j * x j) =
    ∑ j, (∑ w, a w i * a w j) * x j := by
  simp_rw [mul_sumQ, sum_mulQ, mul_assoc]
  exact sum_comm

variable (A : Matrices p)
  (h01 : ∀ n i j, A n i j = 0 ∨ A n i j = 1)
  (h0 : ∀ i j, (∑ w, A 0 w i * A 0 w j) = if i = j then (r : ℚ) else 0)
  (hS : ∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
    (∑ v, A n i v * A n j v) + if i = j then (r : ℚ) else 0)

include h0 hS in
private lemma commutator (x : Vectors p) :
    down A (up A x) = up A (down A x) + (r:ℚ) • x := by
  funext n i
  cases n with
  | zero =>
    change (∑ w, A 0 w i * ∑ j, A 0 w j * x 0 j) = 0 + (r:ℚ) * x 0 i
    rw [gram]
    simp [h0, ite_mul]
  | succ n =>
    change (∑ w, A (n+1) w i * ∑ j, A (n+1) w j * x (n+1) j) =
      (∑ v, A n i v * ∑ j, A n j v * x (n+1) j) + (r:ℚ) * x (n+1) i
    rw [gram, gram (fun v j => A n j v)]
    simp [hS, add_mul, sum_add_distrib, ite_mul]

include h01 in
private lemma entry_sq (n : ℕ) (i : Fin (p (n+1))) (j : Fin (p n)) :
    A n i j * A n i j = A n i j := by
  rcases h01 n i j with h | h <;> rw [h] <;> norm_num

private lemma down_at_zero : down A (ones p 0) = 0 := by
  funext n i
  change (∑ j, A n j i * ones p 0 (n+1) j) = 0
  simp [ones]

include h01 h0 in
private lemma down_at_one : down A (ones p 1) = (r:ℚ) • ones p 0 := by
  funext n i
  change (∑ j, A n j i * ones p 1 (n+1) j) = (r:ℚ) * ones p 0 n i
  cases n with
  | zero =>
    have h := h0 i i
    simp [entry_sq A h01] at h
    simpa [ones] using h
  | succ n => simp [ones]

include h01 hS in
private lemma down_at_succ (n : ℕ) :
    down A (ones p (n+2)) = (r:ℚ) • ones p (n+1) + up A (ones p n) := by
  funext m i
  cases m with
  | zero =>
    change (∑ j, A 0 j i * ones p (n+2) 1 j) = (r:ℚ) * ones p (n+1) 0 i + 0
    simp [ones]
  | succ m =>
    change (∑ j, A (m+1) j i * ones p (n+2) (m+2) j) =
      (r:ℚ) * ones p (n+1) (m+1) i + ∑ j, A m i j * ones p n m j
    by_cases he : m = n
    · subst m
      have h := hS n i i
      simp [entry_sq A h01] at h
      simpa [ones, add_comm] using h
    · simp [ones, he]

include h01 h0 hS in
/-- The diagonal commutator entries imply the needed identities for rank sums,
because every incidence entry is its own square. -/
def system (hp : p 0 = 1) : System r (Vectors p) where
  U := up A
  D := down A
  F := ones p
  B := pair p
  comm := commutator A h0 hS
  adj := adjoint A
  symm := by
    intro n x y
    change (∑ i, x n i * y n i) = ∑ i, y n i * x n i
    exact sum_congr rfl fun _ _ => mul_comm _ _
  pos := by
    intro n x
    change 0 ≤ ∑ i, x n i * x n i
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  base := by rw [norm_ones, hp, Nat.cast_one]
  down_zero := down_at_zero A
  down_one := down_at_one A h01 h0
  down_succ := down_at_succ A h01 hS

end Differential.Incidence
