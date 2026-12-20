import CritAdaptIntegral
import CritPolynomials

/-!
# Integral cyclic decomposition with strict gap growth

A single spare cyclic factor suffices at each step. There is no assumption
on the constant terms except that the spare factor has unit constant
term. The resulting polynomial module isomorphism is integral.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {b r n a : ℕ}

theorem CyclicAt.lift_integral [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] {U : M →ₗ[ℤ] N} {D : N →ₗ[ℤ] M}
    {P : Fin (b+1) → ℤ[X]} {v : Fin (b+1) → M}
    (H : CyclicAt 0 (D.comp U) P v) (hu : ∃ L : N →ₗ[ℤ] M, L.comp U = (LinearMap.id : M →ₗ[ℤ] M))
    (hd : Function.Surjective D) (hc : ∀ i j, i ≤ j → P j ∣ P i)
    (hb : finrank ℤ (Complement U) = b+1) (hP : (P (Fin.last b)).eval 0 ∣ 1) :
    ∃ v', CyclicAt 0 (U.comp D)
      (extendPolys (prefixSet (b+1) (finrank ℤ (Complement U))) P) v' := by
  letI := split_free hu
  choose u hw using fun i => hd (v i)
  have L := H.liftData (by simp) hc hd hw
  have he : prefixSet (b+1) (finrank ℤ (Complement U)) = univ := by
    ext i
    simp [hb,i.isLt]
  apply H.lift_of_adapted (split_injective hu) hb.le hw
  rw [he]
  exact L.adapt_integral hb hP

theorem CyclicAt.pad_level {p : ℕ → ℕ} {m : ℤ} {T : Module.End ℤ M}
    (hc : ∃ v : Fin (maxGap p n) → M, CyclicAt m T (fun i => levelPoly p r n i.val) v)
    (hb : maxGap p n ≤ b) :
    ∃ v : Fin b → M, CyclicAt m T (fun i => levelPoly p r n i.val) v := by
  induction b,hb using Nat.le_induction with
  | base => exact hc
  | succ k hk ih =>
    obtain ⟨v,H⟩ := ih
    refine ⟨Fin.snoc v 0,fun i => levelPoly_monic _ _ _ _,?_,?_,?_⟩
    · rw [Fin.sum_univ_castSucc,Fin.val_last,levelPoly_trivial _ hk,natDegree_one,add_zero]
      exact H.size
    · intro i
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last,map_zero]
      | cast i => rw [Fin.snoc_castSucc]; exact H.kill i
    · intro y
      obtain ⟨f,z,hz⟩ := H.span y
      refine ⟨Fin.snoc f 0,z,?_⟩
      rw [Fin.sum_univ_castSucc,Fin.snoc_last,Fin.snoc_last,map_zero,add_zero]
      simp_rw [Fin.snoc_castSucc]
      exact hz

theorem maxGap_next {p : ℕ → ℕ} (h : maxGap p n ≤ gap p (n+1)) :
    maxGap p (n+1) = gap p (n+1) := by
  apply le_antisymm _ (gap_le_maxGap _ le_rfl)
  apply maxGap_le
  intro i hi
  rcases hi.eq_or_lt with he|hlt
  · exact he ▸ le_refl _
  · exact (gap_le_maxGap _ (Nat.lt_succ_iff.mp hlt)).trans h

namespace System

variable {A : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module.Free ℤ (A n)]
  [∀ n, Module.Finite ℤ (A n)] (S : System A r)

theorem cyclic_integral_step
    (hc : ∃ v : Fin (maxGap (ranks A) n) → A n,
      CyclicAt 0 (S.W n) (fun i => levelPoly (ranks A) r n i.val) v)
    (hg : maxGap (ranks A) n < gap (ranks A) (n+1)) :
    ∃ v : Fin (maxGap (ranks A) (n+1)) → A (n+1),
      CyclicAt 0 (S.W (n+1)) (fun i => levelPoly (ranks A) r (n+1) i.val) v := by
  rw [maxGap_next hg.le]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hg))
  rw [hk] at hg ⊢
  obtain ⟨v,H⟩ := CyclicAt.pad_level hc (le_of_lt hg)
  have hdiv : ∀ i j : Fin (k+1), i ≤ j →
      (levelPoly (ranks A) r n j.val).comp (X - C (r : ℤ)) ∣
      (levelPoly (ranks A) r n i.val).comp (X - C (r : ℤ)) :=
    fun _ _ h => (compRingHom (X - C (r : ℤ))).map_dvd (levelPoly_dvd _ _ _ h)
  have h := (S.shift n H).lift_integral (S.split n) (S.onto n) hdiv
    (by rw [S.complement_rank,hk]) (by
      rw [Fin.val_last,levelPoly_trivial _ (Nat.lt_succ_iff.mp hg),one_comp,eval_one])
  rw [S.complement_rank,levelPoly_step] at h
  exact h

/-- Propagate an integral basis from a checked initial rank by strict growth. -/
theorem cyclic_integral_from (ha : a ≤ n)
    (hc : ∃ v : Fin (maxGap (ranks A) a) → A a,
      CyclicAt 0 (S.W a) (fun i => levelPoly (ranks A) r a i.val) v)
    (hg : ∀ i, a ≤ i → i < n → maxGap (ranks A) i < gap (ranks A) (i+1)) :
    ∃ v : Fin (maxGap (ranks A) n) → A n,
      CyclicAt 0 (S.W n) (fun i => levelPoly (ranks A) r n i.val) v := by
  induction n,ha using Nat.le_induction with
  | base => exact hc
  | succ i hi ih =>
    exact S.cyclic_integral_step (ih (fun j hj hj' => hg j hj (Nat.lt_succ_of_lt hj')))
      (hg i hi (Nat.lt_succ_self i))

/-- Strict growth at all ranks gives the full integral cyclic decomposition. -/
theorem cyclic_integral (h₀ : ranks A 0 = 1) (n : ℕ)
    (hg : ∀ i < n, maxGap (ranks A) i < gap (ranks A) (i+1)) :
    ∃ v : Fin (maxGap (ranks A) n) → A n,
      CyclicAt 0 (S.W n) (fun i => levelPoly (ranks A) r n i.val) v :=
  S.cyclic_integral_from (Nat.zero_le n)
    (cyclic_bottom _ h₀ h₀ _ _ (maxGap_pos h₀ 0)) (fun i _ hi => hg i hi)

end System
end Critical
