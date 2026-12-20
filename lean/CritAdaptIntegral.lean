import CritPrimitive

/-!
# Integral adapted generators

Peel off one generator of maximal order at a time. The quotient by the
primitive representative is free. The remaining prescribed vectors there
satisfy the same spanning and independence conditions. A last generator
of order one leaves a spare coordinate at every nontrivial step.
-/

noncomputable section
namespace Critical
open Module Submodule Finset

variable {E : Type} [AddCommGroup E] {b : ℕ} {H : Submodule ℤ E}
  {d : Fin (b+1) → ℤ} {v : Fin (b+1) → E} {w : E}

theorem project_line (w : E) : project (line w) w = 0 :=
  by simpa using project_up (line w) 1

theorem LiftData.tail (L : LiftData 0 H d v) (hw : w - v 0 ∈ H) :
    LiftData 0 (H.map (project (line w))) (fun i : Fin b => d i.succ)
      (fun i => project (line w) (v i.succ)) := by
  let q := project (line w)
  refine ⟨fun i j h => L.chain i.succ j.succ (Fin.succ_le_succ_iff.mpr h),?_,?_,?_⟩
  · intro i
    exact ⟨_,L.multiples i.succ,map_smul _ _ _⟩
  · intro y
    obtain ⟨y,rfl⟩ := (LinearMap.range (line w)).mkQ_surjective y
    obtain ⟨a,z,ha⟩ := L.span y
    rw [zero_smul,sub_zero,Fin.sum_univ_succ] at ha
    refine ⟨fun i => a i.succ,0,_,H.sub_mem ha (H.smul_mem (a 0) hw),?_⟩
    rw [zero_smul,sub_zero,map_sub,map_sub,map_add,map_sum,map_smul,map_smul,map_sub,
      project_line,zero_sub]
    simp_rw [map_smul]
    change q y - (a 0 • q (v 0) + ∑ i : Fin b, a i.succ • q (v i.succ)) -
      a 0 • -q (v 0) = q y - ∑ i : Fin b, a i.succ • q (v i.succ)
    rw [smul_neg]
    abel
  · intro a z ha i c hc hci
    rw [zero_smul,sub_zero] at ha
    obtain ⟨x,hx,hqx⟩ := ha
    have hq : q x = q (∑ j : Fin b, a j • v j.succ) := by
      rw [map_sum]
      simp_rw [map_smul]
      exact hqx
    obtain ⟨t,ht⟩ := (Submodule.Quotient.eq (LinearMap.range (line w))).mp hq
    have hmem : (∑ j, (Fin.cons t a : Fin (b+1) → ℤ) j • v j) - (0 : ℤ) • (0 : E) ∈ H := by
      rw [zero_smul,sub_zero,Fin.sum_univ_succ,Fin.cons_zero]
      simp_rw [Fin.cons_succ]
      have he : t • v 0 + ∑ j : Fin b, a j • v j.succ = x - t • (w-v 0) := by
        rw [smul_sub,← line_apply w t,ht]
        abel
      rw [he]
      exact H.sub_mem hx (H.smul_mem _ hw)
    simpa only [Fin.cons_succ] using L.detect (Fin.cons t a) 0 hmem i.succ c hc hci

theorem adapted_cons (hw : w - v 0 ∈ H)
    (h : Adapted 0 (H.map (project (line w))) (univ : Finset (Fin b))
      (fun i => project (line w) (v i.succ))) :
    Adapted 0 H univ v := by
  obtain ⟨u,hu,hs⟩ := h
  choose t ht hq using fun i => Submodule.mem_map.mp (hu i)
  let v' : Fin b → E := fun i => t i + v i.succ
  have he : ∀ i, project (line w) (v' i) = u i := fun i => by
    rw [show v' i = t i + v i.succ from rfl,map_add,hq,sub_add_cancel]
  refine ⟨Fin.cons w v',?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hw
    | succ i => simpa [v'] using ht i
  · intro x
    obtain ⟨a,z,ha⟩ := hs (project (line w) x)
    rw [zero_smul,add_zero] at ha
    have hx : project (line w) x = project (line w) (∑ i, a i • v' i) := by
      rw [map_sum]
      simp_rw [map_smul,he]
      exact ha.symm
    obtain ⟨c,hc⟩ := (Submodule.Quotient.eq (LinearMap.range (line w))).mp hx
    refine ⟨Fin.cons c a,0,?_⟩
    rw [zero_smul,add_zero,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_zero]
    simp_rw [Fin.cons_succ]
    rw [← line_apply w c,hc,sub_add_cancel]

theorem LiftData.single [Module.Free ℤ E] [Module.Finite ℤ E]
    {d : Fin 1 → ℤ} {v : Fin 1 → E} (L : LiftData 0 H d v)
    (he : finrank ℤ E = 1) (hd : d 0 ∣ 1) : Adapted 0 H univ v := by
  have hall : ∀ x : E, x ∈ H := by
    intro x
    obtain ⟨a,ha⟩ := hd
    have h := H.smul_mem a (L.annihilate x)
    rwa [← mul_smul,mul_comm,← ha,one_smul] at h
  let B := finBasisOfFinrankEq ℤ E he
  exact ⟨B,fun _ => hall _,fun x => ⟨fun i => B.repr x i,0,by rw [B.sum_repr,zero_smul,add_zero]⟩⟩

theorem LiftData.adapt_integral [Module.Free ℤ E] [Module.Finite ℤ E]
    (L : LiftData 0 H d v) (he : finrank ℤ E = b+1) (hd : d (Fin.last b) ∣ 1) :
    Adapted 0 H univ v := by
  induction b generalizing E with
  | zero => exact L.single he hd
  | succ b ih =>
    obtain ⟨w,hw,hf⟩ := L.primitive (by omega)
    letI := split_free hf
    have he' : finrank ℤ (Complement (line w)) = b+1 := by
      have hc := complement_size (split_injective hf)
      rw [finrank_self,he] at hc
      exact Nat.succ.inj hc
    exact adapted_cons hw (ih (L.tail hw) he' hd)

end Critical
