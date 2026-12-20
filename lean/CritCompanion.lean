import CritInduced
import Mathlib.LinearAlgebra.Determinant

/-!
# Reading a polynomial block by a finite integer matrix

The matrix columns are the successive reduced products of the second
relation. Their cokernel is the polynomial block. The absolute determinant
is the order of that cokernel, with value zero for an infinite group.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

theorem coker_of_equiv {T : Module.End ℤ A} {U : Module.End ℤ B} (e : A ≃ₗ[ℤ] B)
    (h : ∀ x, e (T x) = U (e x)) : Nonempty (Coker T ≃ₗ[ℤ] Coker U) := by
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(h x).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨_,⟨x,rfl⟩,h x⟩

theorem coker_matrix (B : Basis (Fin n) ℤ A) (T : Module.End ℤ A) :
    Nonempty (Coker (LinearMap.toMatrix B B T).mulVecLin ≃ₗ[ℤ] Coker T) := by
  have h : ∀ x, B.equivFun (T x) = (LinearMap.toMatrix B B T).mulVecLin (B.equivFun x) :=
    fun x => (LinearMap.toMatrix_mulVec_repr B B T x).symm
  exact ⟨(coker_of_equiv B.equivFun h).some.symm⟩

theorem abs_det_equiv (e : A ≃ₗ[ℤ] A) : (LinearMap.det e.toLinearMap).natAbs = 1 := by
  rw [← LinearEquiv.coe_det,← Int.isUnit_iff_natAbs_eq]
  exact Units.isUnit _

theorem abs_det_smith {T : Module.End ℤ (Fin n → ℤ)} {s : Fin n → ℕ} (hs : Smith T s) :
    (LinearMap.det T).natAbs = ∏ i, s i := by
  obtain ⟨e,f,he⟩ := hs.bases
  let M := Matrix.diagonal fun i => (s i : ℤ)
  have h : e.toLinearMap.comp T = (Matrix.toLin' M).comp f.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
    exact he x i
  have hh := congrArg (fun g => (LinearMap.det g).natAbs) h
  dsimp only at hh
  rw [LinearMap.det_comp,LinearMap.det_comp,Int.natAbs_mul,Int.natAbs_mul,abs_det_equiv,
    abs_det_equiv,one_mul,mul_one,← LinearMap.det_toMatrix' (Matrix.toLin' M),
    LinearMap.toMatrix'_toLin',Matrix.det_diagonal,← Nat.cast_prod,Int.natAbs_natCast] at hh
  exact hh

theorem matrix_smith (M : Matrix (Fin n) (Fin n) ℤ) :
    ∃ s : Fin n → ℕ, Smith M.mulVecLin s := by
  have h := smith_exists M.mulVecLin
  rwa [finrank_fin_fun] at h

theorem abs_det_card (M : Matrix (Fin n) (Fin n) ℤ) :
    M.det.natAbs = Nat.card (Coker M.mulVecLin) := by
  obtain ⟨s,hs⟩ := matrix_smith M
  have he : LinearMap.toMatrix' M.mulVecLin = M := LinearMap.toMatrix'_toLin' M
  rw [Nat.card_congr hs.cokernel.some.toEquiv,Nat.card_pi]
  simp_rw [Nat.card_zmod]
  exact (congrArg (fun N => N.det.natAbs) he.symm).trans
    (by rw [LinearMap.det_toMatrix',abs_det_smith hs])

/-- The `j`-th column consists of the coefficients of `X^j Q` modulo `P`. -/
def companionBlock (P Q : ℤ[X]) : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ :=
  fun i j => ((X^j.val * Q) %ₘ P).coeff i.val

theorem companion_matrix {P : ℤ[X]} (hP : P.Monic) (Q : ℤ[X]) :
    companionBlock P Q = LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hP)
      (AdjoinRoot.powerBasisAux' hP) (blockAction P Q) := by
  ext i j
  have hj : AdjoinRoot.powerBasisAux' hP j = AdjoinRoot.mk P (X^j.val) := by
    rw [_root_.map_pow,AdjoinRoot.mk_X]
    exact (AdjoinRoot.powerBasis' hP).basis_eq_pow j
  rw [LinearMap.toMatrix_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun,hj,
    blockAction_apply,mul_comm,← _root_.map_mul,AdjoinRoot.modByMonicHom_mk]
  rfl

theorem companion_cokernel {P : ℤ[X]} (hP : P.Monic) (Q : ℤ[X]) :
    Nonempty (Coker (companionBlock P Q).mulVecLin ≃ₗ[ℤ] Block P Q) := by
  rw [companion_matrix hP]
  exact ⟨(coker_matrix _ _).some.trans (block_cokernel _ _).some⟩

theorem companion_det {P : ℤ[X]} (hP : P.Monic) (Q : ℤ[X]) :
    (companionBlock P Q).det.natAbs = Nat.card (Block P Q) := by
  rw [abs_det_card,Nat.card_congr (companion_cokernel hP Q).some.toEquiv]

theorem companion_product {ι : Type} (s : Finset ι) (a : ι → ℤ) (Q : ℤ[X])
    (h : ∀ i ∈ s, Q.eval (a i) ≠ 0) :
    (companionBlock (∏ i ∈ s, (X - C (a i))) Q).det.natAbs =
      ∏ i ∈ s, (Q.eval (a i)).natAbs := by
  rw [companion_det (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)),block_card _ _ _ h]

theorem companion_nonsingular {P Q : ℤ[X]} (hP : P.Monic) [Finite (Block P Q)] :
    (companionBlock P Q).det ≠ 0 := by
  have h : 0 < (companionBlock P Q).det.natAbs := by rw [companion_det hP]; exact Nat.card_pos
  exact Int.natAbs_ne_zero.mp h.ne'

theorem matrix_dvd_iff (d : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    DivisibleMap d M.mulVecLin ↔ ∀ i j, (d : ℤ) ∣ M i j := by
  constructor
  · intro h i j
    obtain ⟨x,hx⟩ := h (Pi.single j 1)
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at hx
    exact ⟨x i,congrFun hx i⟩
  · intro h x
    have hd : ∀ i, (d : ℤ) ∣ M.mulVecLin x i := by
      intro i
      change (d : ℤ) ∣ ∑ j, M i j * x j
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h i j) (x j)
    choose y hy using hd
    exact ⟨y,funext hy⟩

end Critical
