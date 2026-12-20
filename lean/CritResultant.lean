import CritCompanion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Determinant of a polynomial block over the complex numbers

The power basis identifies the matrix for Q with Q evaluated on
multiplication by X. Factoring Q over ℂ reduces the determinant to the
characteristic polynomial of this multiplication operator. This permits
any monic first modulus, including those obtained by interchanging the
relations, and counts repeated roots with their multiplicity.
-/

namespace Critical
open Polynomial
noncomputable section

variable {P : ℤ[X]} {n : Type} [DecidableEq n] [Fintype n]

theorem companion_aeval (hp : P.Monic) (Q : ℤ[X]) :
    aeval (companionBlock P X) Q = companionBlock P Q := by
  let f := (LinearMap.toMatrixAlgEquiv (AdjoinRoot.powerBasisAux' hp)).toAlgHom.comp
    (Algebra.lmul ℤ (AdjoinRoot P))
  have he (Q : ℤ[X]) : companionBlock P Q = f (AdjoinRoot.mk P Q) := companion_matrix hp Q
  rw [he,he,AdjoinRoot.mk_X,aeval_algHom_apply,AdjoinRoot.aeval_eq]

theorem companion_charpoly (hp : P.Monic) : (companionBlock P X).charpoly = P := by
  let A := companionBlock P X
  apply eq_of_monic_of_dvd_of_natDegree_le hp A.charpoly_monic
  · have h := A.aeval_self_charpoly
    rw [show A = companionBlock P X from rfl,companion_aeval hp,companion_matrix hp] at h
    have he : blockAction P A.charpoly = 0 :=
      (LinearMap.toMatrix _ _).injective (h.trans (map_zero _).symm)
    have hz := LinearMap.congr_fun he 1
    rw [blockAction_apply, mul_one, LinearMap.zero_apply] at hz
    exact AdjoinRoot.mk_eq_zero.mp hz
  · rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]

namespace Determinant

variable (A : Matrix n n ℂ)

def Formula (Q : ℂ[X]) : Prop :=
  (aeval A Q).det = (A.charpoly.roots.map (fun a => Q.eval a)).prod

theorem roots_size : A.charpoly.roots.card = Fintype.card n :=
  (splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans A.charpoly_natDegree_eq_dim

theorem constant (c : ℂ) : Formula A (C c) := by
  unfold Formula
  simp only [aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.det_smul,Matrix.det_one,
    mul_one,eval_C,Multiset.map_const',Multiset.prod_replicate,roots_size]

theorem linear (b : ℂ) : Formula A (X-C b) := by
  unfold Formula
  have he : (algebraMap ℂ (Matrix n n ℂ)) b = Matrix.scalar n b := by
    ext i j
    simp [Matrix.algebraMap_eq_diagonal,Matrix.scalar_apply]
    rfl
  have h := eval_eq_prod_roots_sub_of_monic_of_splits_id
    A.charpoly_monic (IsAlgClosed.splits _) b
  rw [_root_.map_sub,aeval_X,aeval_C,he,← neg_sub,Matrix.det_neg,
    ← Matrix.eval_charpoly,h]
  rw [← roots_size A, ← Multiset.card_map (f := fun a => b-a) (s := A.charpoly.roots),
    ← Multiset.prod_map_neg]
  simp [Multiset.map_map]

theorem mul {P Q : ℂ[X]} (hp : Formula A P) (hq : Formula A Q) : Formula A (P*Q) := by
  unfold Formula at *
  simp only [_root_.map_mul, Matrix.det_mul, hp, hq, eval_mul, Multiset.prod_map_mul]

theorem linear_factors (s : Multiset ℂ) :
    Formula A (s.map fun b => X - C b).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using constant A 1
  | @cons b s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact mul A (linear A b) ih

theorem all (Q : ℂ[X]) : Formula A Q := by
  rw [eq_prod_roots_of_splits_id (IsAlgClosed.splits Q)]
  exact mul A (constant _ _) (linear_factors _ _)

theorem integral (A : Matrix n n ℤ) (Q : ℤ[X]) :
    (((aeval A Q).det : ℤ) : ℂ) =
      ((A.charpoly.map (algebraMap ℤ ℂ)).roots.map (fun a => aeval a Q)).prod := by
  let h := Algebra.ofId ℤ ℂ
  let B := h.mapMatrix A
  have he : B.charpoly = A.charpoly.map (algebraMap ℤ ℂ) :=
    Matrix.charpoly_map A (algebraMap ℤ ℂ)
  have hf : ((aeval A Q).det : ℂ) = (aeval B (Q.map (algebraMap ℤ ℂ))).det := by
    rw [aeval_map_algebraMap,show B = h.mapMatrix A from rfl,aeval_algHom_apply]
    exact (algebraMap ℤ ℂ).map_det (aeval A Q)
  rw [hf,show _ = _ from all B (Q.map (algebraMap ℤ ℂ)),he]
  simp only [eval_map_algebraMap]

theorem product_norm (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih => simp [ih]

end Determinant

/-- The determinant identity, including possibly singular specializations. -/
theorem companion_roots (hp : P.Monic) (Q : ℤ[X]) :
    ((companionBlock P Q).det : ℂ) =
      ((P.map (algebraMap ℤ ℂ)).roots.map (fun a => aeval a Q)).prod := by
  rw [← companion_aeval hp,Determinant.integral,companion_charpoly hp]

theorem companion_abs_roots (hp : P.Monic) (Q : ℤ[X]) :
    ((companionBlock P Q).det.natAbs : ℝ) =
      ((P.map (algebraMap ℤ ℂ)).roots.map (fun a => ‖aeval a Q‖)).prod := by
  rw [Int.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, companion_roots hp,
    Determinant.product_norm,Multiset.map_map]
  rfl

end
end Critical
