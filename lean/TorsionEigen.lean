import BlocksPrefix
import TorsionIntegral

/-!
# The two simple top eigenvalues

Interchanging the factors preserves each nonzero eigenspace dimension. Two
applications of the differential identity then reduce the highest eigenvalue
of `CCᵀ` to the single column from the bottom rank. The argument works over
every linearly ordered field.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

namespace Eigen

variable {K : Type*} [Field K] {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  [DecidableEq P] [DecidableEq V]

/-- The eigenspace as a kernel, compatible with the critical matrix. -/
def space (a : K) (M : Matrix V V K) : Submodule K (V → K) :=
  LinearMap.ker (a • (1 : Matrix V V K) - M).mulVecLin

theorem mem (a : K) (M : Matrix V V K) (x : V → K) :
    x ∈ space a M ↔ M.mulVecLin x = a • x := by
  rw [space, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm, Matrix.mulVecLin_apply]

theorem send [DecidableEq B] (a : K) (A : Matrix B V K) (D : Matrix V B K)
    (x : space a (A * D)) : D.mulVecLin x ∈ space a (D * A) := by
  rw [mem, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  have hx := (mem _ _ _).1 x.2
  rw [Matrix.mulVecLin_mul, LinearMap.comp_apply] at hx
  rw [hx, map_smul]

/-- The map `D` identifies the nonzero eigenspaces of `AD` and `DA`. -/
def swap [DecidableEq B] {a : K} (ha : a ≠ 0) (A : Matrix B V K) (D : Matrix V B K) :
    space a (A * D) ≃ₗ[K] space a (D * A) where
  toFun x := ⟨D.mulVecLin x, send a A D x⟩
  invFun y := a⁻¹ • (⟨A.mulVecLin y, send a D A y⟩ : space a (A * D))
  left_inv x := by
    apply Subtype.ext
    change a⁻¹ • A.mulVecLin (D.mulVecLin x) = x.val
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, (mem _ _ _).1 x.2,
      inv_smul_smul₀ ha]
  right_inv y := by
    apply Subtype.ext
    change D.mulVecLin (a⁻¹ • A.mulVecLin y) = y.val
    rw [map_smul, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, (mem _ _ _).1 y.2,
      inv_smul_smul₀ ha]
  map_add' x y := Subtype.ext (map_add D.mulVecLin x.val y.val)
  map_smul' a x := Subtype.ext (map_smul D.mulVecLin a x.val)

theorem shift (a b : K) (M : Matrix V V K) :
    space a (M + b • (1 : Matrix V V K)) = space (a - b) M := by
  rw [space, space, sub_smul, sub_add_eq_sub_sub, sub_right_comm]

def base (K P : Type*) [One K] : Matrix P (Fin 1) K := Matrix.of fun _ _ => 1

variable {r : ℕ} {D : Matrix V P ℤ} {C : Matrix B V ℤ} (h : Prefix r D C)

include h in
theorem base_gram (K : Type*) [Field K] :
    (base K P)ᵀ * base K P = (r : K) • (1 : Matrix (Fin 1) (Fin 1) K) := by
  ext i j
  have he : i = j := Subsingleton.elim _ _
  subst j
  simp [Matrix.mul_apply, base, h.points]

include h in
theorem first_gram (K : Type*) [Field K] :
    (D.map (Int.castRingHom K))ᵀ * D.map (Int.castRingHom K) =
      base K P * (base K P)ᵀ + (r : K) • (1 : Matrix P P K) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.add_apply, base, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, one_smul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  simpa using congr_arg (Int.cast : ℤ → K) (h.stars i j)

include h in
theorem second_gram (K : Type*) [Field K] :
    (C.map (Int.castRingHom K))ᵀ * C.map (Int.castRingHom K) =
      D.map (Int.castRingHom K) * (D.map (Int.castRingHom K))ᵀ +
      (r : K) • (1 : Matrix V V K) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simpa using congr_arg (Int.cast : ℤ → K) (h.gram i j)

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem base_eigen (a b : K) :
    Module.finrank K (space a (b • (1 : Matrix (Fin 1) (Fin 1) K))) =
      if a = b then 1 else 0 := by
  split
  · next he =>
    subst a
    rw [space, sub_self, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top,
      Module.finrank_pi, Fintype.card_fin]
  · next he =>
    rw [Submodule.finrank_eq_zero]
    ext x
    rw [mem, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_eq_zero,
      ← sub_smul, smul_eq_zero_iff_right (sub_ne_zero.mpr (Ne.symm he)), Submodule.mem_bot]

include h in
theorem first_top (a : K) (ha : (r : K) < a) :
    Module.finrank K (space a ((D.map (Int.castRingHom K))ᵀ * D.map (Int.castRingHom K))) =
      if a = 2 * r then 1 else 0 := by
  rw [first_gram h, shift, (swap (sub_pos.mpr ha).ne' _ _).finrank_eq,
    base_gram h, base_eigen]
  exact if_congr (by constructor <;> intro he <;> linarith) rfl rfl

include h in
theorem second_top (a : K) (ha : 2 * (r : K) < a) :
    Module.finrank K (space a ((C.map (Int.castRingHom K))ᵀ * C.map (Int.castRingHom K))) =
      if a = 3 * r then 1 else 0 := by
  have h₁ : (r : K) < a - r := by linarith
  have h₂ : a - r ≠ 0 := by have : (0 : K) ≤ r := Nat.cast_nonneg _; linarith
  rw [second_gram h, shift, (swap h₂ _ _).finrank_eq, first_top h _ h₁]
  exact if_congr (by constructor <;> intro he <;> linarith) rfl rfl

include h in
theorem gram_top [DecidableEq B] (a : K) (ha : 2 * (r : K) < a) :
    Module.finrank K (space a (C.map (Int.castRingHom K) * (C.map (Int.castRingHom K))ᵀ)) =
      if a = 3 * r then 1 else 0 := by
  have hn : a ≠ 0 := by have : (0 : K) ≤ r := Nat.cast_nonneg _; linarith
  rw [(swap hn _ _).finrank_eq, second_top h a ha]

end Eigen
end
end TorsionRealization
