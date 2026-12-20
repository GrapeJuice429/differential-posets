import CritCritical
import TowerWalk
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Characteristic polynomial of a balanced word sum

The rectangular characteristic-polynomial identity works after
evaluating any polynomial. Factoring out its constant term allows us to
push the remaining operator from the larger to the smaller rank. In
particular the strict top eigenvalue has algebraic multiplicity one.
-/
noncomputable section
namespace Critical
open Module Polynomial Finset
open scoped Classical

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

private lemma subtract_constant (T : End ℤ M) (F : ℤ[X]) :
    aeval T F - F.eval 0 • (1 : End ℤ M) = T * aeval T F.divX := by
  have h := congrArg (aeval T) (X_mul_divX_add F)
  rw [coeff_zero_eq_eval_zero,_root_.map_add,_root_.map_mul,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one] at h
  exact sub_eq_iff_eq_add.mpr h.symm

variable [Free ℤ M] [Free ℤ N] [Module.Finite ℤ M] [Module.Finite ℤ N]

private lemma rectangular (U : M →ₗ[ℤ] N) (D : N →ₗ[ℤ] M)
    (h : finrank ℤ M ≤ finrank ℤ N) :
    (U.comp D).charpoly = X^(finrank ℤ N-finrank ℤ M) * (D.comp U).charpoly := by
  let m := finBasis ℤ M
  let n := finBasis ℤ N
  rw [← LinearMap.charpoly_toMatrix _ n,← LinearMap.charpoly_toMatrix _ m,
    LinearMap.toMatrix_comp n m n,LinearMap.toMatrix_comp m n m,
    Matrix.charpoly_mul_comm_of_le _ _ (by simpa using h),Fintype.card_fin,Fintype.card_fin]

theorem rectangular_polynomial (U : M →ₗ[ℤ] N) (D : N →ₗ[ℤ] M)
    (h : finrank ℤ M ≤ finrank ℤ N) (F : ℤ[X]) :
    (aeval (U.comp D) F).charpoly = (X-C (F.eval 0))^(finrank ℤ N-finrank ℤ M) *
      (aeval (D.comp U) F).charpoly := by
  let D' := D.comp (aeval (U.comp D) F.divX)
  have hu : U.comp D' = aeval (U.comp D) F - F.eval 0 • (1 : End ℤ N) := by
    rw [subtract_constant]; rfl
  have hd : D'.comp U = aeval (D.comp U) F - F.eval 0 • (1 : End ℤ M) := by
    rw [subtract_constant]
    apply LinearMap.ext
    intro x
    exact congrArg D (aeval_intertwines (T := D.comp U) (S := U.comp D)
      U (fun _ => rfl) F.divX x)
  have hr := rectangular U D' h
  rw [hu,hd,LinearMap.charpoly_sub_smul,LinearMap.charpoly_sub_smul] at hr
  have hs := congrArg (fun f : ℤ[X] => f.comp (X-C (F.eval 0))) hr
  simpa only [comp_assoc,mul_comp,pow_comp,add_comp,X_comp,C_comp,sub_add_cancel,comp_X] using hs

end

namespace System
variable {M : ℕ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Free ℤ (M i)]
    [∀ i, Module.Finite ℤ (M i)] {n r : ℕ} (S : System M r)

theorem charpoly_eval (n : ℕ) (F : ℤ[X]) :
    (aeval (S.W n) F).charpoly =
      ∏ j ∈ range (n+1), (X-C (F.eval ((r:ℤ)*j)))^gap (ranks M) (n-j) := by
  induction n generalizing F with
  | zero =>
    have h := subtract_constant (0 : End ℤ (M 0)) F
    rw [zero_mul] at h
    have h' := congrArg LinearMap.charpoly h
    rw [LinearMap.charpoly_sub_smul,LinearMap.charpoly_zero] at h'
    have hs := congrArg (fun f : ℤ[X] => f.comp (X-C (F.eval 0))) h'
    simp only [comp_assoc,pow_comp,add_comp,X_comp,C_comp,sub_add_cancel,comp_X] at hs
    simpa [gap_at_zero,ranks] using hs
  | succ n ih =>
    have h : ranks M n ≤ ranks M (n+1) := by have := S.rank_step n; omega
    rw [W_succ,rectangular_polynomial _ _ h, DU,prod_range_succ']
    have eq : aeval (S.W n + (r:ℤ) • LinearMap.id) F =
        aeval (S.W n) (F.comp (X+C (r:ℤ))) := by
      rw [aeval_comp,_root_.map_add,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
      rfl
    rw [eq,ih,mul_comm]
    congr 1
    · apply prod_congr rfl
      intro j _
      rw [eval_comp,eval_add,eval_X,eval_C,Nat.cast_succ,mul_add,mul_one,Nat.succ_sub_succ_eq_sub]


theorem charpoly_W (n : ℕ) :
    (S.W n).charpoly = ∏ j ∈ range (n+1), (X-C ((r:ℤ)*j))^gap (ranks M) (n-j) := by
  simpa using S.charpoly_eval n X

theorem charpoly_DU (n : ℕ) :
    ((S.D n).comp (S.U n)).charpoly =
      ∏ j ∈ range (n+1), (X-C ((r:ℤ)*(j+1)))^gap (ranks M) (n-j) := by
  have h := S.charpoly_eval n (X + C (r:ℤ))
  rw [DU]
  simp only [_root_.map_add,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    eval_add,eval_X,eval_C] at h
  simpa only [mul_add,mul_one,_root_.map_add] using h

include S in
theorem injective_DU (hr : 0 < r) (n : ℕ) :
    Function.Injective ((S.D n).comp (S.U n)) := by
  let T := (S.D n).comp (S.U n)
  have ne : T.charpoly.eval 0 ≠ 0 := by
    unfold T
    rw [S.charpoly_DU,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j _
    rw [eval_pow,eval_sub,eval_X,eval_C,zero_sub]
    exact pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (by omega) (by omega)))
  rw [injective_iff_map_eq_zero]
  intro x hx
  have e := congrArg (aeval T) (divX_mul_X_add T.charpoly)
  rw [_root_.map_add,_root_.map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    LinearMap.aeval_self_charpoly,coeff_zero_eq_eval_zero] at e
  have eq := LinearMap.congr_fun e x
  change T x = 0 at hx
  rw [LinearMap.add_apply,Module.End.mul_apply,hx,map_zero,zero_add,
    LinearMap.smul_apply,Module.End.one_apply,LinearMap.zero_apply] at eq
  exact (smul_eq_zero.mp eq).resolve_left ne

theorem top_simple (h₀ : ranks M 0 = 1) {F : ℤ[X]} (h : TopValue r n F) :
    rootMultiplicity (F.eval ((r:ℤ)*n)) (aeval (S.W n) F).charpoly = 1 := by
  have ne := (LinearMap.charpoly_monic (aeval (S.W n) F)).ne_zero
  rw [S.charpoly_eval,prod_range_succ] at ne ⊢
  rw [rootMultiplicity_mul ne,rootMultiplicity_X_sub_C_pow,Nat.sub_self,gap_at_zero,h₀,
    rootMultiplicity_eq_zero,zero_add]
  rw [IsRoot.def,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_pow,eval_sub,eval_X,eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (h j (mem_range.mp hj)).ne')

theorem word_spectrum (w : WordSum n) :
    (w.run S).charpoly =
      ∏ j ∈ range (n+1), (X-C ((w.poly r).eval ((r:ℤ)*j)))^gap (ranks M) (n-j) := by
  rw [WordSum.run_eq_aeval,S.charpoly_eval]

theorem word_top_simple (h₀ : ranks M 0 = 1) (hr : 0 < r) (w : WordSum n) :
    rootMultiplicity ((w.poly r).eval ((r:ℤ)*n)) (w.run S).charpoly = 1 := by
  rw [WordSum.run_eq_aeval]
  exact S.top_simple h₀ (w.strict_top hr)

end System
end Critical
