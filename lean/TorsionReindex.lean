import TorsionPairing
import TorsionSums

/-!
# Invariance under changes of the finite enumerations

Permuting rows and columns transports the lattice of integral images,
preserves its rational dot product, and takes its integral sublattice
onto the corresponding one. It therefore gives an isometry of the
marked Gram torsion groups.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

variable {V B V' B' : Type*} [Fintype V] [Fintype B] [Fintype V'] [Fintype B']
  {C : Matrix B V ℤ} {C' : Matrix B' V' ℤ}

/-- The abstract up-map torsion is isomorphic to the marked subgroup. -/
def torMark (C : Matrix B V ℤ) (hC : Injective C.mulVecLin) :
    TorCok C ≃+ (gramMarked C hC).H :=
  (torCokTranspose C hC).trans (markEquiv C hC)

def Isometry.upEquiv {hC : Injective C.mulVecLin} {hC' : Injective C'.mulVecLin}
    (g : Isometry (gramMarked C hC) (gramMarked C' hC')) :
    TorCok C ≃+ TorCok C' :=
  ((torMark C hC).trans g.markEquiv).trans (torMark C' hC').symm

namespace Reindex

variable (f : B ≃ B') (e : V ≃ V') (h : ∀ i j, C' (f i) (e j) = C i j)

include h

omit [Fintype B] [Fintype B']
theorem rational (x : R C') :
    (fun j => x.val (e j)) ∈ R C := by
  apply (mem_R C _).mpr
  refine ⟨fun i => rows C' x (f i), ?_⟩
  funext i
  change intVec (rows C' x) (f i) = _
  rw [rows_eq, mulVecLin_apply, mulVecLin_apply]
  change ∑ j, ratMat C' (f i) j * x.val j = ∑ j, ratMat C i j * x.val (e j)
  rw [← Equiv.sum_comp e (fun j => ratMat C' (f i) j * x.val j)]
  simp [h]

def transport : R C' →+ R C where
  toFun x := ⟨_, rational f e h x⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem onto : Surjective (transport f e h) := by
  have h' : ∀ i j, C (f.symm i) (e.symm j) = C' i j := by
    intro i j
    rw [← h, f.apply_symm_apply, e.apply_symm_apply]
  intro x
  refine ⟨transport f.symm e.symm h' x, Subtype.ext ?_⟩
  funext j
  change x.val (e.symm (e j)) = x.val j
  rw [e.symm_apply_apply]

theorem integral (x : R C') :
    transport f e h x ∈ (intLift C).range ↔ x ∈ (intLift C').range := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun j => z (e.symm j), Subtype.ext ?_⟩
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [intLift_coe, intVec_apply, e.symm_apply_apply]
    exact congrFun (congrArg Subtype.val hz) j
  · rintro ⟨z, rfl⟩
    exact ⟨fun j => z (e j), rfl⟩

theorem pairing (x y : R C') :
    latticeForm C (transport f e h x) (transport f e h y) = latticeForm C' x y :=
  congrArg qz (Equiv.sum_comp e (fun j => x.val j * y.val j))

def gram (hC : Injective C.mulVecLin) (hC' : Injective C'.mulVecLin) :
    Isometry (gramMarked C' hC') (gramMarked C hC) := by
  refine commonIsometry _ _ (toG C' hC') (toG_surjective C' hC')
    ((toG C hC).comp (transport f e h)) ((toG_surjective C hC).comp (onto f e h)) ?_ ?_
  · intro x y
    change gramForm C hC (toG C hC _) (toG C hC _) =
      gramForm C' hC' (toG C' hC' x) (toG C' hC' y)
    rw [gramForm_toG, gramForm_toG, pairing]
  · intro x
    change toG C hC (transport f e h x) ∈ (markMap C hC).range ↔
      toG C' hC' x ∈ (markMap C' hC').range
    rw [toG_mem_mark, toG_mem_mark, integral]

end Reindex
end
end TorsionRealization
