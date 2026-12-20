import CritInduced

/-!
# Lower matrices in ranks zero and one

The rank-zero matrix vanishes for every parameter. The same happens in
rank one when the first gap vanishes. In particular these include both
small lower matrices singled out in the proof of (4).
-/

noncomputable section
namespace Critical.System
open Polynomial Finset

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] {r : ℕ} (S : System M r)

theorem lower_single (S : System M 1) (m : ℕ) :
    criticalMatrix (S.W m) 1 m (rising 1 1) = (m : ℤ) • LinearMap.id - S.W m := by
  rw [criticalMatrix,rising_succ,rising_zero,one_mul,eval_add,eval_X,eval_C,
    _root_.map_add,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    Module.End.one_eq_id,Nat.cast_one,one_mul,add_smul]
  abel

theorem lower_bottom (k : ℕ) : S.lowerMatrix k k = 0 := by
  rw [S.lowerMatrix_eq le_rfl]
  suffices h : ∀ m, m = 0 → criticalMatrix (S.W m) r m (rising r k) = 0 from
    h _ (Nat.sub_self _)
  rintro _ rfl
  rw [criticalMatrix_eq,centered_factor,_root_.map_mul,_root_.map_sub,aeval_X,S.W_zero,
    Nat.cast_zero,mul_zero,_root_.map_zero,_root_.map_zero,sub_zero,zero_mul,neg_zero]

variable [∀ n, Module.Free ℤ (M n)] [∀ n, Module.Finite ℤ (M n)]

theorem critical_rank_one (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0) (F : ℤ[X]) :
    criticalMatrix (S.W 1) r 1 F = 0 := by
  have h := S.annihilator h₀ 1
  have hL : levels (ranks M) 1 0 = {0} := by
    ext i
    rw [mem_levels,mem_singleton]
    by_cases hi : i ≤ 1
    · interval_cases i <;> simp [gap_at_zero,h₀,h₁]
    · omega
  rw [levelPoly,hL,prod_singleton,rootAt_zero] at h
  rw [criticalMatrix_eq,centered_factor,_root_.map_mul,h,zero_mul,neg_zero]

theorem lower_rank_one (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0) (k : ℕ) :
    S.lowerMatrix (k+1) k = 0 := by
  rw [S.lowerMatrix_eq (Nat.le_succ _)]
  suffices h : ∀ m, m = 1 → criticalMatrix (S.W m) r m (rising r k) = 0 from
    h _ (by omega)
  rintro _ rfl
  exact S.critical_rank_one h₀ h₁ _

end Critical.System
