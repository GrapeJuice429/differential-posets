import CritIntegral

/-!
# Integral lifting at a small last constant

At the few short plateaus of the ordinary Young lattices the last
constant term can be -2 or 3. Every invertible residue there lifts to
an integral unit. A zero-dimensional complementary lattice needs no lift.
-/

noncomputable section
namespace Critical
open Module Submodule Polynomial Finset
open scoped Classical

def SmallConstant (d : ℤ) : Prop := d ∣ 1 ∨ d = -2 ∨ d = 3

theorem SmallConstant.unit_or_neg {d : ℤ} (h : SmallConstant d) {a b : ℤ}
    (he : d ∣ a * b - 1) : d ∣ 1 - a ∨ d ∣ -1 - a := by
  by_cases ha : d ∣ a
  · have hd := dvd_sub (dvd_mul_of_dvd_left ha b) he
    rw [sub_sub_cancel] at hd
    exact Or.inl (dvd_sub hd ha)
  rcases h with hu|rfl|rfl
  · exact Or.inl (hu.trans (one_dvd _))
  · have h : ¬(2 : ℤ) ∣ a := by simpa using ha
    simp only [neg_dvd]
    omega
  omega

namespace LiftData
variable {E : Type} [AddCommGroup E] [Module.Free ℤ E] [Module.Finite ℤ E]
    {H : Submodule ℤ E} {b : ℕ}

theorem single_small {d : Fin 1 → ℤ} {v : Fin 1 → E}
    (L : LiftData 0 H d v) (he : finrank ℤ E = 1) (hd : SmallConstant (d 0)) :
    Adapted 0 H univ v := by
  let B := finBasisOfFinrankEq ℤ E he
  let a := B.repr (v 0) 0
  have eqv : v 0 = a • B 0 := by
    simpa [a] using (B.sum_repr (v 0)).symm
  obtain ⟨f,hf⟩ := L.dual_generator
  rw [eqv,map_smul,smul_eq_mul] at hf
  obtain ⟨u,hu,hud⟩ : ∃ u : ℤ, u*u = 1 ∧ d 0 ∣ u-a := by
    rcases hd.unit_or_neg hf with h|h
    · exact ⟨1,by decide,h⟩
    exact ⟨-1,by decide,h⟩
  refine ⟨fun _ => u • B 0,?_,?_⟩
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [eqv,← sub_smul]
    obtain ⟨c,hc⟩ := hud
    rw [hc,mul_comm,mul_smul]
    exact H.smul_mem _ (L.annihilate _)
  intro x
  refine ⟨fun i => B.repr x i * u,0,?_⟩
  rw [zero_smul,add_zero]
  simpa [← mul_smul,mul_assoc,hu] using B.sum_repr x

theorem adapt_small {d : Fin (b+1) → ℤ} {v : Fin (b+1) → E}
    (L : LiftData 0 H d v) (he : finrank ℤ E = b+1)
    (hd : SmallConstant (d (Fin.last b))) : Adapted 0 H univ v := by
  induction b generalizing E with
  | zero => exact L.single_small he hd
  | succ b ih =>
    obtain ⟨w,hw,hf⟩ := L.primitive (by omega)
    letI := split_free hf
    have he' : finrank ℤ (Complement (line w)) = b+1 := by
      have hc := complement_size (split_injective hf)
      rw [finrank_self,he] at hc
      exact Nat.succ.inj hc
    exact adapted_cons hw (ih (L.tail hw) he' hd)

end LiftData

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {b : ℕ}

theorem CyclicAt.lift_small [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] {U : M →ₗ[ℤ] N} {D : N →ₗ[ℤ] M}
    {P : Fin (b+1) → ℤ[X]} {v : Fin (b+1) → M}
    (H : CyclicAt 0 (D.comp U) P v) (hu : ∃ L : N →ₗ[ℤ] M, L.comp U = LinearMap.id)
    (hd : Function.Surjective D) (hc : ∀ i j, i ≤ j → P j ∣ P i)
    (hb : finrank ℤ (Complement U) = b+1) (hP : SmallConstant ((P (Fin.last b)).eval 0)) :
    ∃ v', CyclicAt 0 (U.comp D)
      (extendPolys (prefixSet (b+1) (finrank ℤ (Complement U))) P) v' := by
  letI := split_free hu
  choose u hw using fun i => hd (v i)
  have L := H.liftData (by simp) hc hd hw
  apply H.lift_of_adapted (split_injective hu) hb.le hw
  rw [show prefixSet (b+1) (finrank ℤ (Complement U)) = univ from by ext i; simp [hb,i.isLt]]
  exact L.adapt_small hb hP

namespace System
variable {A : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module.Free ℤ (A n)]
  [∀ n, Module.Finite ℤ (A n)] {r n : ℕ} (S : System A r)

def IntegralLevel (n : ℕ) : Prop :=
  ∃ v : Fin (maxGap (ranks A) n) → A n,
    CyclicAt 0 (S.W n) (fun i => levelPoly (ranks A) r n i.val) v

theorem integral_no_gap (h : S.IntegralLevel n) (hg : gap (ranks A) (n+1) = 0) :
    S.IntegralLevel (n+1) := by
  letI := split_free (S.split n)
  have hzero := (S.complement_rank n).trans hg
  haveI : Subsingleton (Complement (S.U n)) := Module.finrank_zero_iff.mp hzero
  obtain ⟨v,H⟩ := h
  choose u hu using fun j => S.onto n (v j)
  have ha : Adapted 0 (residueKernel (S.U n) (S.D n))
      (prefixSet (maxGap (ranks A) n) (finrank ℤ (Complement (S.U n))))
      (fun j => project (S.U n) (u j)) :=
    ⟨_,fun _ => by rw [sub_self]; exact Submodule.zero_mem _,
      fun _ => ⟨0,0,Subsingleton.elim _ _⟩⟩
  have hh := (S.shift n H).lift_of_adapted (S.up_injective n)
    (hzero.le.trans (Nat.zero_le _)) hu ha
  have hm : maxGap (ranks A) (n+1) = maxGap (ranks A) n := by
    rw [maxGap,maxGap,range_add_one,sup_insert,hg,sup_eq_right.mpr (Nat.zero_le _)]
  rw [S.complement_rank,levelPoly_step] at hh
  unfold IntegralLevel
  rw [hm]
  exact hh

theorem integral_step_small (h : S.IntegralLevel n)
    (hg : maxGap (ranks A) n ≤ gap (ranks A) (n+1)) (hp : 0 < gap (ranks A) (n+1))
    (hd : SmallConstant ((levelPoly (ranks A) r n (gap (ranks A) (n+1) - 1)).eval (-(r:ℤ)))) :
    S.IntegralLevel (n+1) := by
  unfold IntegralLevel
  rw [maxGap_next hg]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hk] at hg hd ⊢
  obtain ⟨v,H⟩ := CyclicAt.pad_level h hg
  have hdiv : ∀ i j : Fin (k+1), i ≤ j →
      (levelPoly (ranks A) r n j.val).comp (X - C (r : ℤ)) ∣
      (levelPoly (ranks A) r n i.val).comp (X - C (r : ℤ)) :=
      fun _ _ h => (compRingHom (X - C (r : ℤ))).map_dvd (levelPoly_dvd _ _ _ h)
  have he := (S.shift n H).lift_small (S.split n) (S.onto n) hdiv
    (by rw [S.complement_rank,hk]) (by
      rw [Fin.val_last,eval_comp,eval_sub,eval_X,eval_C,zero_sub]
      exact hd)
  rw [S.complement_rank,levelPoly_step] at he
  exact he

end System
end Critical
