import TowerWords

/-! # Operator formula for all legal balanced walks -/

noncomputable section
namespace Critical
open Polynomial

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] {r n m b : ℕ}

namespace System

variable (S : System M r)

/-- Raise along a whole interval of ranks. -/
def raise (h : n ≤ b) : M n →ₗ[ℤ] M b :=
  Nat.leRecOn (C := fun k => M n →ₗ[ℤ] M k) h
    (fun {k} L => (S.U k).comp L) LinearMap.id

@[simp] theorem raise_self (n : ℕ) : S.raise (le_refl n) = LinearMap.id :=
  Nat.leRecOn_self _

theorem raise_succ (h : n ≤ b) :
    S.raise (Nat.le_succ_of_le h) = (S.U b).comp (S.raise h) :=
  Nat.leRecOn_succ h _

theorem raise_injective (h : n ≤ b) : Function.Injective (S.raise h) := by
  induction b, h using Nat.le_induction with
  | base => rw [raise_self]; exact Function.injective_id
  | succ b h ih =>
    rw [S.raise_succ h]
    exact (S.up_injective _).comp ih

theorem raise_up (h : n + 1 ≤ b) (x : M n) :
    S.raise h (S.U n x) = S.raise (Nat.le_of_succ_le h) x := by
  induction b, h using Nat.le_induction with
  | base => rw [raise_self, S.raise_succ (le_refl n), raise_self]; rfl
  | succ b h ih =>
    rw [S.raise_succ h, S.raise_succ (Nat.le_of_succ_le h)]
    exact congrArg (S.U b) ih

theorem raise_down (h : n + 1 ≤ b) (x : M (n + 1)) :
    S.raise (Nat.le_of_succ_le h) (S.D n x) = S.raise h (S.W (n+1) x) :=
  (S.raise_up h (S.D n x)).symm

theorem W_up (i : ℕ) (x : M i) : S.W (i+1) (S.U i x) = S.U i (S.W i x + (r : ℤ) • x) :=
  congrArg (S.U i) (LinearMap.congr_fun (S.DU i) x)

theorem down_W (i : ℕ) (x : M (i+1)) :
    S.D i (S.W (i+1) x) = S.W i (S.D i x) + (r : ℤ) • S.D i x :=
  LinearMap.congr_fun (S.DU i) (S.D i x)

end System

namespace Walk

def run (S : System M r) : {m : ℕ} → Walk n m → (M n →ₗ[ℤ] M m)
  | _, .done => LinearMap.id
  | _, .up p => (S.U _).comp (p.run S)
  | _, .down p => (S.D _).comp (p.run S)

/-- The commutator depends only on the net height of a path. -/
theorem W_run (p : Walk n m) (S : System M r) (x : M n) :
    S.W m (p.run S x) = p.run S (S.W n x + ((r : ℤ) * ((m : ℤ) - n)) • x) := by
  induction p with
  | done => simp [run]
  | @up m p ih =>
    rw [run, LinearMap.comp_apply, LinearMap.comp_apply, System.W_up, ih,
      show (r : ℤ) * ((↑(m+1) : ℤ) - n) = r * ((m : ℤ) - n) + r by push_cast; ring,
      add_smul, ← add_assoc, map_add (p.run S) (_ + _), map_smul]
  | @down m p ih =>
    have h := S.down_W m (p.run S x)
    rw [ih, show (r : ℤ) * ((↑(m+1) : ℤ) - n) = r * ((m : ℤ) - n) + r by push_cast; ring,
      add_smul, ← add_assoc, map_add (p.run S) (_ + _), map_smul, map_add, map_smul] at h
    exact (add_right_cancel h).symm

/-- At any sufficiently high common rank, the two maps agree without
needing inverses for up or down. -/
theorem raised (p : Walk n m) (S : System M r) (hn : n ≤ b) (hm : m ≤ b)
    (hb : n + p.length ≤ b) (x : M n) :
    S.raise hm (p.run S x) = S.raise hn (aeval (S.W n) (p.poly r) x) := by
  induction p generalizing x with
  | done => simp [run, poly]
  | @up m p ih =>
    simp only [length] at hb
    rw [run, LinearMap.comp_apply, System.raise_up, poly]
    exact ih _ (by omega) x
  | @down m p ih =>
    simp only [length] at hb
    have hp : m + 1 ≤ b := by have := p.length_eq; omega
    rw [run, LinearMap.comp_apply, System.raise_down S hp, p.W_run, poly,
      _root_.map_mul, Module.End.mul_apply, _root_.map_add (aeval (S.W n)), aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, Nat.cast_add, Nat.cast_one]
    exact ih hp (by omega) _

/-- The height product of §1 acts by the original word on the entire rank. -/
theorem run_eq_aeval (p : Walk n n) (S : System M r) :
    p.run S = aeval (S.W n) (p.poly r) := by
  apply LinearMap.ext
  intro x
  have h := Nat.le_add_right n p.length
  exact S.raise_injective h (p.raised S h h le_rfl x)

end Walk

/-- A nonempty sum of nonempty balanced legal words with positive multiplicities. -/
structure WordSum (n : ℕ) where
  count : ℕ
  nonempty : 0 < count
  path : Fin count → Walk n n
  mult : Fin count → ℕ
  mult_pos : ∀ i, 0 < mult i
  path_pos : ∀ i, 0 < (path i).downs

namespace WordSum

def single (p : Walk n n) (h : 0 < p.downs) : WordSum n :=
  ⟨1, Nat.one_pos, fun _ => p, fun _ => 1, fun _ => Nat.one_pos, fun _ => h⟩

variable (w : WordSum n)

/-- Sum the height products with the indicated multiplicities. -/
def poly (r : ℕ) : ℤ[X] :=
  ∑ i, C (w.mult i : ℤ) * (w.path i).poly r

/-- Apply the original operators to the whole rank. -/
def run (S : System M r) : Module.End ℤ (M n) :=
  ∑ i, (w.mult i : ℤ) • (w.path i).run S

theorem run_eq_aeval (S : System M r) :
    w.run S = aeval (S.W n) (w.poly r) := by
  rw [run, poly, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Walk.run_eq_aeval, _root_.map_mul, aeval_C, Algebra.smul_def]

theorem eval_poly (r : ℕ) (x : ℤ) :
    (w.poly r).eval x = ∑ i, (w.mult i : ℤ) * ((w.path i).poly r).eval x := by
  change evalRingHom x (w.poly r) = _
  rw [poly, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact eval_mul.trans (congrArg (· * _) eval_C)

theorem strict_top (hr : 0 < r) (j : ℕ) (hj : j < n) :
    (w.poly r).eval ((r : ℤ) * j) < (w.poly r).eval ((r : ℤ) * n) := by
  rw [eval_poly, eval_poly]
  have hn : Nonempty (Fin w.count) := ⟨⟨0,w.nonempty⟩⟩
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    mul_lt_mul_of_pos_left ((w.path i).strict_top hr (w.path_pos i) j hj)
      (by exact_mod_cast w.mult_pos i)

@[simp] theorem single_poly (p : Walk n n) (h : 0 < p.downs) (r : ℕ) :
    (single p h).poly r = p.poly r := by simp [poly, single]

@[simp] theorem single_run (p : Walk n n) (h : 0 < p.downs) (S : System M r) :
    (single p h).run S = p.run S := by simp [run, single]

end WordSum
end Critical
