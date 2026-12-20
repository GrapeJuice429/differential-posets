import TowerDifferential
import CritSystem
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-!
# Integral splitting for primitive Young products

For each color separately, triangular elimination puts a power of its
weight times every basis vector in the image of the down map. Bézout's
identity for those powers then gives surjectivity over the integers.
Transposing a right inverse splits the up map.
-/

noncomputable section
namespace Critical.Young

open YoungDiagram
open scoped Matrix Classical
variable {c n : ℕ}

/-- Free group with basis the colored diagrams of the given rank. -/
abbrev Level (c n : ℕ) := DiagramsAt c n → ℤ

@[simp] theorem level_ranks (c : ℕ) : Critical.ranks (Level c) = ranks c :=
  funext fun _ => Module.finrank_fintype_fun_eq_card ℤ

def content (d : Fin c → ℕ) := Finset.univ.gcd d

def matrix (d : Fin c → ℕ) (n : ℕ) : Matrix (DiagramsAt c (n+1)) (DiagramsAt c n) ℤ :=
  Matrix.of fun B A => weight d A.val B.val

def up (d : Fin c → ℕ) (n : ℕ) : Level c n →ₗ[ℤ] Level c (n+1) :=
  (matrix d n).mulVecLin

def down (d : Fin c → ℕ) (n : ℕ) : Level c (n+1) →ₗ[ℤ] Level c n :=
  (matrix d n)ᵀ.mulVecLin

def basis (A : DiagramsAt c n) : Level c n := Pi.single A 1

theorem expand (v : Level c n) : ∑ A, v A • basis A = v := by
  funext B
  simp [basis, Finset.sum_apply, Pi.single_apply]

theorem up_basis (d : Fin c → ℕ) (A : DiagramsAt c n) (B : DiagramsAt c (n+1)) :
    up d n (basis A) B = weight d A.val B.val := by
  rw [up, basis, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

theorem down_basis (d : Fin c → ℕ) (A : DiagramsAt c n) (B : DiagramsAt c (n+1)) :
    down d n (basis B) A = weight d A.val B.val := by
  rw [down, basis, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

theorem down_up_matrix (d : Fin c → ℕ) (n : ℕ) :
    (matrix d (n+1))ᵀ * matrix d (n+1) =
      matrix d n * (matrix d n)ᵀ + (parameter d : ℤ) • (1 : Matrix _ _ ℤ) := by
  ext A B
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact differential d A B

theorem down_up_bottom (d : Fin c → ℕ) :
    (matrix d 0)ᵀ * matrix d 0 =
      (parameter d : ℤ) • (1 : Matrix _ _ ℤ) := by
  ext A B
  have he : A = B := (Gaetz.empty_unique A).trans (Gaetz.empty_unique B).symm
  rw [Matrix.smul_apply, Matrix.one_apply, if_pos he, smul_eq_mul, mul_one]
  exact up_bottom d A B

theorem mulVecLin_const {I : Type} [Fintype I] [DecidableEq I] (r : ℤ) :
    (r • (1 : Matrix I I ℤ)).mulVecLin = r • LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- Append a box at the right of the first row in a specified color. -/
def bump (A : DiagramsAt c n) (j : Fin c) : DiagramsAt c (n+1) :=
  insertAt A j 0 (zero_addable _)

theorem bump_edge (A : DiagramsAt c n) (j : Fin c) : Edge A.val (bump A j).val j :=
  edge_insert _ _ _ _

def width (A : DiagramsAt c n) (j : Fin c) : ℕ := (A.val j).rowLen 0

theorem width_le (A : DiagramsAt c n) (j : Fin c) : width A j ≤ n :=
  (rlen_bound _ _).trans ((card_le_size _ _).trans_eq A.property)

/-- Every other predecessor contains the newly added box. -/
theorem triangular {A B : DiagramsAt c n} {j : Fin c} (h : B ≠ A)
    (hb : B.val ≤ (bump A j).val) : width A j < width B j := by
  have he := common_sup h.symm (bump_edge A j).le hb
  have hm : (0,width A j) ∈ (bump A j).val j := by
    simp only [bump, insertAt, Function.update_self]
    exact Finset.mem_insert_self _ _
  rw [← he] at hm
  exact mem_iff_lt_rowLen.mp ((mem_sup.mp hm).resolve_left (end_missing _ _))

/-- This uses a power of a single weight. No primitivity assumption yet. -/
theorem weight_pow_mem (d : Fin c → ℕ) (j : Fin c) (k : ℕ) (A : DiagramsAt c n)
    (hk : n < width A j + k) :
    (d j : ℤ)^k • basis A ∈ LinearMap.range (down d n) := by
  induction k generalizing A with
  | zero => have := width_le A j; omega
  | succ k ih =>
    let S := LinearMap.range (down d n)
    let v := down d n (basis (bump A j))
    have hv : v ∈ S := ⟨_, rfl⟩
    have hdiag : v A = d j := (down_basis _ _ _).trans (weight_edge d (bump_edge A j))
    have off : (d j : ℤ)^k • (∑ B ∈ Finset.univ.erase A, v B • basis B) ∈ S := by
      rw [Finset.smul_sum]
      refine S.sum_mem fun B hB => ?_
      by_cases hb : B.val ≤ (bump A j).val
      · have hw := triangular (Finset.mem_erase.mp hB).1 hb
        rw [smul_comm]
        exact S.smul_mem _ (ih B (by omega))
      · have hz : v B = 0 := (down_basis _ _ _).trans (weight_zero d hb)
        rw [hz, zero_smul, smul_zero]
        exact S.zero_mem
    have htotal := (Finset.sum_erase_add Finset.univ (fun B => v B • basis B)
      (Finset.mem_univ A)).trans (expand v)
    have hv' := S.smul_mem ((d j : ℤ)^k) hv
    rw [← htotal, smul_add] at hv'
    rw [pow_succ, mul_smul]
    simpa only [hdiag] using (S.add_mem_iff_right off).mp hv'

/-- Bézout closure of integer multiples lying in a submodule. -/
theorem gcd_mem {M : Type} [AddCommGroup M] {I : Type} (S : Submodule ℤ M) (x : M)
    (f : I → ℕ) (s : Finset I) (h : ∀ i ∈ s, (f i : ℤ) • x ∈ S) :
    ((s.gcd f : ℕ) : ℤ) • x ∈ S := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha := h i (Finset.mem_insert_self _ _)
    have hb := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.gcd_insert]
    change (↑(Nat.gcd (f i) (s.gcd f)) : ℤ) • x ∈ S
    rw [Nat.gcd_eq_gcd_ab, add_smul, mul_smul, mul_smul, smul_comm (f i : ℤ),
      smul_comm ((s.gcd f : ℕ) : ℤ)]
    exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)

theorem gcd_powers {d : Fin c → ℕ} (hd : content d = 1) (k : ℕ) :
    Finset.univ.gcd (fun j => d j ^ k) = 1 := by
  by_contra hn
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd hn
  have h' : p ∣ content d :=
    Finset.dvd_gcd fun j hj => hp.dvd_of_dvd_pow (h.trans (Finset.gcd_dvd hj))
  exact hp.not_dvd_one (hd ▸ h')

theorem down_onto {d : Fin c → ℕ} (hd : content d = 1) (n : ℕ) :
    Function.Surjective (down d n) := by
  have hb (A : DiagramsAt c n) : basis A ∈ LinearMap.range (down d n) := by
    have h := gcd_mem (LinearMap.range (down d n)) (basis A) (fun j => d j ^ (n+1))
      Finset.univ (fun j _ => by
        rw [Nat.cast_pow]
        exact weight_pow_mem d j _ _ (by omega))
    simpa only [gcd_powers hd, Nat.cast_one, one_smul] using h
  intro x
  change x ∈ LinearMap.range (down d n)
  rw [← expand x]
  exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (hb A)

theorem up_split {d : Fin c → ℕ} (hd : content d = 1) (n : ℕ) :
    ∃ L : Level c (n+1) →ₗ[ℤ] Level c n, L.comp (up d n) = LinearMap.id := by
  choose y hy using fun A : DiagramsAt c n => down_onto hd n (basis A)
  let R : Matrix (DiagramsAt c (n+1)) (DiagramsAt c n) ℤ := Matrix.of fun B A => y A B
  have hr : (matrix d n)ᵀ * R = 1 := by
    ext A B
    rw [Matrix.one_apply]
    exact (congrFun (hy B) A).trans (Pi.single_apply _ _ _)
  have hl := congrArg Matrix.transpose hr
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at hl
  exact ⟨Rᵀ.mulVecLin, by rw [up, ← Matrix.mulVecLin_mul, hl, Matrix.mulVecLin_one]⟩

/-- The split differential system needed for the local lifting calculation. -/
def system (d : Fin c → ℕ) (hd : content d = 1) : System (Level c) (parameter d) where
  U := up d
  D := down d
  split := up_split hd
  onto := down_onto hd
  start := by rw [down, up, ← Matrix.mulVecLin_mul, down_up_bottom, mulVecLin_const]
  step n := by
    rw [down, up, ← Matrix.mulVecLin_mul, down_up_matrix, Matrix.mulVecLin_add,
      Matrix.mulVecLin_mul, mulVecLin_const]
    rfl

end Critical.Young
