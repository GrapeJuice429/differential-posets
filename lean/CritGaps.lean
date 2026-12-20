import CritPolynomials

/-!
# Forced roots and gap inequalities

The higher-rank gap dominates every earlier gap separated by a distance
whose product with the differential parameter is greater than one.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {A : Type} [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]

theorem CyclicAt.annihilator {ι : Type} [Fintype ι] {m : ℤ}
    {T : Module.End ℤ A} {P : ι → ℤ[X]} {v : ι → A} (H : CyclicAt m T P v)
    (hm : ¬ m ∣ 1) {Q : ℤ[X]} (hq : ∀ i, P i ∣ Q) : aeval T Q = 0 := by
  obtain ⟨d,hd,h⟩ := H.clear
  apply LinearMap.ext
  intro y
  obtain ⟨f,hf⟩ := h y
  apply LinearMap.lsmul_injective (congr_one_ne_zero hm hd)
  rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, LinearMap.zero_apply, smul_zero,
    ← map_smul, ← hf, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨g,hg⟩ := hq i
  rw [← Module.End.mul_apply, ← map_mul, hg, mul_comm (P i), mul_right_comm,
    map_mul, Module.End.mul_apply, H.kill, map_zero]

omit [Module.Finite ℤ A] in
theorem injective_of_annihilator {T : Module.End ℤ A} {Q : ℤ[X]} (h : aeval T Q = 0)
    (hq : Q.eval 0 ≠ 0) : Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hz := LinearMap.congr_fun h x
  rw [apply_split] at hz
  have hcomm : aeval T (X : ℤ[X]) (aeval T Q.divX x) = aeval T Q.divX (aeval T (X : ℤ[X]) x) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  rw [aeval_X] at hcomm
  rw [hcomm, hx, map_zero, zero_add, LinearMap.zero_apply] at hz
  exact (smul_eq_zero.mp hz).resolve_left hq

namespace System

variable {r n i : ℕ} {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M r)

theorem annihilator (h₀ : ranks M 0 = 1) (n : ℕ) :
    aeval (S.W n) (levelPoly (ranks M) r n 0) = 0 := by
  obtain ⟨_,H⟩ := S.cyclic_prime h₀ Nat.prime_two n (fun _ hi => gap_le_maxGap _ hi)
  exact H.annihilator (Nat.prime_iff_prime_int.mp Nat.prime_two).not_dvd_one
    (fun i => levelPoly_dvd _ _ _ (Nat.zero_le i.val))

theorem du_injective (h₀ : ranks M 0 = 1) (hr : 0 < r) (n : ℕ) :
    Function.Injective ((S.D n).comp (S.U n)) := by
  obtain ⟨_,H⟩ := S.cyclic_prime h₀ Nat.prime_two n (fun _ hi => gap_le_maxGap _ hi)
  apply injective_of_annihilator ((S.shift n H).annihilator
    (Nat.prime_iff_prime_int.mp Nat.prime_two).not_dvd_one
    (Q := (levelPoly (ranks M) r n 0).comp (X - C (r : ℤ)))
    (fun i => (compRingHom _).map_dvd (levelPoly_dvd _ _ _ (Nat.zero_le i.val))))
  rw [eval_comp, levelPoly, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C, sub_sub,
    ← rootAt_succ r (mem_levels.mp hi).1, zero_sub, neg_ne_zero, rootAt]
  exact mul_ne_zero (Int.ofNat_ne_zero.mpr hr.ne')
    (Int.ofNat_ne_zero.mpr (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (mem_levels.mp hi).1)).ne')

include S in
theorem gap_bound (h₀ : ranks M 0 = 1) (hi : i < n) (hri : 1 < r * (n-i)) :
    gap (ranks M) i ≤ gap (ranks M) n := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases hzero : gap (ranks M) i = 0
    · rw [hzero]; exact Nat.zero_le _
    have hi' := Nat.lt_succ_iff.mp hi
    obtain ⟨ℓ,hℓ,hd⟩ := Nat.exists_prime_and_dvd hri.ne'
    obtain ⟨_,H⟩ := S.cyclic_prime h₀ hℓ n (fun _ hj => gap_le_maxGap _ hj)
    let j : Fin (maxGap (ranks M) n) :=
      ⟨gap (ranks M) i - 1, lt_of_lt_of_le (Nat.sub_one_lt hzero) (gap_le_maxGap _ hi')⟩
    have hroot := levelPoly_root r hi' (show j.val < gap (ranks M) i from Nat.sub_one_lt hzero)
    have hv : (ℓ : ℤ) ∣ ((levelPoly (ranks M) r n j.val).comp (X - C (r : ℤ))).eval 0 := by
      rw [eval_comp]
      apply dvd_trans _ (eval_dvd hroot)
      rw [eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C, sub_sub,
        ← rootAt_succ r hi', zero_sub, Int.dvd_neg, rootAt, ← Nat.cast_mul]
      exact Int.natCast_dvd_natCast.mpr hd
    have h := (S.shift n H).forced_index hℓ (S.split n) (S.onto n)
      (fun _ _ hij => (compRingHom _).map_dvd (levelPoly_dvd _ _ _ hij)) j hv
    rw [S.complement_rank] at h
    exact Nat.le_of_pred_lt h

include S in
theorem gaps_monotone (h₀ : ranks M 0 = 1) (hr : 1 < r) : Monotone (gap (ranks M)) := by
  apply monotone_nat_of_le_succ
  intro n
  exact S.gap_bound h₀ (Nat.lt_succ_self n) (by simpa using hr)

end System
end Critical
