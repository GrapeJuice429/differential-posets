import CompressionLattice
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# A presentation with twice the number of retained coordinates

The first generators are arbitrary integral lifts of the new generators
of the row quotient. The remaining generators are represented by columns
of Pᵀ S⁻¹. We identify the entire kernel of this generating map. This
also records the marked subgroup as the image of the first set.
-/
namespace TorsionRealization.Compression
open Matrix Function
noncomputable section

variable {B V I : Type*} [Fintype B] [Fintype V] [Fintype I]

/-- The two-by-two block matrix, acting on columns. -/
def presentation (P : Matrix I V ℤ) (S : Matrix I I ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ :=
  Matrix.fromBlocks Sᵀ (-(P * Pᵀ)) 0 S

theorem presentation_apply (P : Matrix I V ℤ) (S : Matrix I I ℤ) (z w : I → ℤ) :
    (presentation P S).mulVecLin (Sum.elim z w) =
    Sum.elim (Sᵀ.mulVecLin z - (P * Pᵀ).mulVecLin w) (S.mulVecLin w) := by
  rw [presentation,Matrix.mulVecLin_apply,Matrix.fromBlocks_mulVec,Sum.elim_comp_inl,
    Sum.elim_comp_inr,Matrix.zero_mulVec,zero_add,Matrix.neg_mulVec,sub_eq_add_neg]
  rfl

theorem presentation_det [DecidableEq I] (P : Matrix I V ℤ) (S : Matrix I I ℤ) :
    (presentation P S).det = S.det ^ 2 := by
  rw [presentation,Matrix.det_fromBlocks_zero₂₁,Matrix.det_transpose,pow_two]

omit [Fintype I] in
private theorem halves (x : I ⊕ I → ℤ) :
    ∃ z t, x = Sum.elim z t :=
  ⟨x ∘ Sum.inl,x ∘ Sum.inr,by funext j; cases j <;> rfl⟩

namespace Data
variable {C : Matrix B V ℤ} {P : Matrix I V ℤ} {S : Matrix I I ℤ} (h : Data C P S)

/-- Sending the reduced row quotient to the marked subgroup. -/
def mark : Cok Sᵀ →+ TorCok (C * Cᵀ) :=
  (markMap C h.full_C).comp h.cok.symm.toAddMonoidHom

theorem mark_injective : Injective h.mark :=
  (markMap_injective C h.full_C).comp h.cok.symm.injective

theorem mark_range : h.mark.range = (gramMarked C h.full_C).H := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨h.cok.symm z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨h.cok z,by rw [mark,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]⟩

theorem mark_apply (v : V → ℤ) :
    h.mark (cokMk Sᵀ (P.mulVecLin v)) = toG C h.full_C (intLift C v) := by
  rw [mark,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,← h.cok_apply,
    AddEquiv.symm_apply_apply,markMap_mk]

/-- The map from the free group on the two sets of generators. -/
def gens : (I ⊕ I → ℤ) →+ TorCok (C * Cᵀ) where
  toFun x := h.mark (cokMk Sᵀ (x ∘ Sum.inl)) + toG C h.full_C (h.second (x ∘ Sum.inr))
  map_zero' := by
    change h.mark (cokMk Sᵀ 0) + toG C h.full_C (h.second 0) = 0
    simp
  map_add' x y := by
    change h.mark (cokMk Sᵀ ((x ∘ Sum.inl) + (y ∘ Sum.inl))) +
      toG C h.full_C (h.second ((x ∘ Sum.inr) + (y ∘ Sum.inr))) = _
    rw [map_add,map_add,map_add,map_add,add_add_add_comm]

theorem gens_apply (z t : I → ℤ) :
    h.gens (Sum.elim z t) = h.mark (cokMk Sᵀ z) + toG C h.full_C (h.second t) := rfl

theorem gens_surjective : Surjective h.gens := by
  intro y
  obtain ⟨x,rfl⟩ := toG_surjective C h.full_C y
  obtain ⟨z,t,rfl⟩ := h.generate x
  exact ⟨Sum.elim (P.mulVecLin z) t,by rw [gens_apply,mark_apply,map_add]⟩

theorem gens_on_S (z w : I → ℤ) :
    h.gens (Sum.elim z (S.mulVecLin w)) = h.mark (cokMk Sᵀ (z + (P * Pᵀ).mulVecLin w)) := by
  rw [gens_apply,second_S,Matrix.mulVecLin_mul P Pᵀ,LinearMap.comp_apply,map_add,map_add,mark_apply]

theorem gens_zero (x : I ⊕ I → ℤ) :
    h.gens x = 0 ↔ cokMk (presentation P S) x = 0 := by
  rw [cokMk_zero_iff]
  constructor
  · obtain ⟨z,t,rfl⟩ := halves x
    intro hx
    have ht : toG C h.full_C (h.second t) ∈ (markMap C h.full_C).range := by
      rw [gens_apply] at hx
      rw [eq_neg_of_add_eq_zero_right hx]
      exact (markMap C h.full_C).range.neg_mem ⟨h.cok.symm (cokMk Sᵀ z),rfl⟩
    obtain ⟨w,rfl⟩ := (h.second_integral_iff t).mp ((toG_mem_mark C h.full_C _).mp ht)
    rw [gens_on_S] at hx
    have hz := (injective_iff_map_eq_zero _).mp h.mark_injective _ hx
    obtain ⟨u,hu⟩ := (cokMk_zero_iff _ _).mp hz
    exact ⟨Sum.elim u w, by rw [presentation_apply,hu,add_sub_cancel_right]⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨z,w,rfl⟩ := halves v
    rw [presentation_apply,gens_on_S,sub_add_cancel,cokMk_mulVec,map_zero]

/-- The displayed integer block matrix presents exactly the torsion
of the integral Gram cokernel. -/
def equiv : Cok (presentation P S) ≃+ TorCok (C * Cᵀ) :=
  commonEquiv (cokMk _) (cokMk_surjective _) h.gens h.gens_surjective
    (fun x => (h.gens_zero x).symm)

@[simp] theorem equiv_apply (x : I ⊕ I → ℤ) :
    h.equiv (cokMk (presentation P S) x) = h.gens x :=
  commonEquiv_apply _ _ _ _ _ _

theorem marked (g : TorCok (C * Cᵀ)) :
    g ∈ (gramMarked C h.full_C).H ↔
      ∃ z, h.equiv (cokMk (presentation P S) (Sum.elim z 0)) = g := by
  rw [← h.mark_range]
  simp only [equiv_apply,gens_apply,map_zero,add_zero]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := cokMk_surjective _ y
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩


include h

theorem full_transpose : Injective Sᵀ.mulVecLin := by
  intro x y e
  apply intVec_injective
  apply LinearMap.injective_iff_surjective.mpr (ratMat_transpose_surjective h.full)
  rw [← intVec_mulVec,← intVec_mulVec,e]

variable [DecidableEq I]

theorem torsion_card : Nat.card (TorCok C) = S.det.natAbs := by
  have eq : (LinearMap.det Sᵀ.mulVecLin).natAbs = Nat.card (Cok Sᵀ) :=
    Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective Sᵀ.mulVecLin h.full_transpose)
  rw [← LinearMap.det_toMatrix',show LinearMap.toMatrix' Sᵀ.mulVecLin = Sᵀ from
    LinearMap.toMatrix'_toLin' _,Matrix.det_transpose] at eq
  exact (Nat.card_congr h.torsion.toEquiv).trans eq.symm

theorem gram_order : Nat.card (TorCok (C * Cᵀ)) = S.det.natAbs ^ 2 := by
  rw [gram_card C h.full_C,h.torsion_card]

theorem presentation_index : Nat.card (Cok (presentation P S)) = S.det.natAbs ^ 2 :=
  (Nat.card_congr h.equiv.toEquiv).trans h.gram_order

end Data

/-- Compression in the setting of §6.3, with surjectivity of P,
kernel containment, the residual row lattice, and full rank of S as
the only hypotheses. -/
theorem compress {C : Matrix B V ℤ} {P : Matrix I V ℤ} {S : Matrix I I ℤ}
    (onto : Surjective P.mulVecLin)
    (kernel : LinearMap.ker P.mulVecLin ≤ LinearMap.range Cᵀ.mulVecLin)
    (image : Submodule.map P.mulVecLin (LinearMap.range Cᵀ.mulVecLin) =
      LinearMap.range Sᵀ.mulVecLin)
    (full : Injective S.mulVecLin) :
    Nonempty (TorCok C ≃+ Cok Sᵀ) ∧
    Nonempty (TorCok (C * Cᵀ) ≃+
      Cok (Matrix.fromBlocks Sᵀ (-(P * Pᵀ)) (0 : Matrix I I ℤ) S)) := by
  let h : Data C P S := ⟨onto,kernel,image,full⟩
  exact ⟨⟨h.torsion⟩,⟨h.equiv.symm⟩⟩

end
end TorsionRealization.Compression
