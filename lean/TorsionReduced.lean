import TorsionForestMatrix
import Compression
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Existence of the compressed presentation in §6.3

The image of the old row lattice has finite index in the free group on
the retained roots, so a square integral basis matrix exists. Combining
this fact with the signed projection proves the compression hypotheses
from the original matrix alone.
-/
namespace TorsionRealization.Compression
open Matrix Function
open scoped Classical
noncomputable section

variable {B V I : Type} [Fintype B] [Fintype V] [Fintype I]
  {C : Matrix B V ℤ} {P : Matrix I V ℤ}

lemma transpose_full {S : Matrix I I ℤ} (h : Injective Sᵀ.mulVecLin) :
    Injective S.mulVecLin := by
  have k := ratMat_transpose_surjective h
  rw [transpose_transpose] at k
  intro x y e
  apply intVec_injective
  apply LinearMap.injective_iff_surjective.mpr k
  rw [← intVec_mulVec,← intVec_mulVec,e]

/-- The residual row lattice has a full square basis. -/
theorem residual (hC : Injective C.mulVecLin) (hp : Surjective P.mulVecLin) :
    ∃ S : Matrix I I ℤ, Injective S.mulVecLin ∧
      Submodule.map P.mulVecLin (LinearMap.range Cᵀ.mulVecLin) = LinearMap.range Sᵀ.mulVecLin := by
  let L := LinearMap.range Cᵀ.mulVecLin
  let M := Submodule.map P.mulVecLin L
  letI := cokTranspose_finite hC
  let n := Nat.card (Cok Cᵀ)
  have pos : 0 < n := Nat.card_pos
  have inM (x : I → ℤ) : n • x ∈ M := by
    obtain ⟨y,rfl⟩ := hp x
    have hy : n • cokMk Cᵀ y = 0 := card_nsmul_eq_zero'
    rw [← map_nsmul,cokMk_zero_iff] at hy
    exact ⟨n • y,hy,map_nsmul _ _ _⟩
  let lift := (n • LinearMap.id (R := ℤ) (M := I → ℤ)).codRestrict M inM
  have inj : Injective lift := by
    intro x y e
    exact nsmul_right_injective pos.ne' (congrArg Subtype.val e : n • x = n • y)
  have rk : Module.finrank ℤ (I → ℤ) = Module.finrank ℤ M :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) M.finrank_le
  let e := LinearEquiv.ofFinrankEq _ _ rk
  let m := M.subtype.comp e.toLinearMap
  let S := (LinearMap.toMatrix' m)ᵀ
  have eq : Sᵀ.mulVecLin = m := by
    rw [show S = _ from rfl,transpose_transpose]
    exact Matrix.toLin'_toMatrix' _
  refine ⟨S,transpose_full ?_,?_⟩
  · rw [eq]
    exact M.subtype_injective.comp e.injective
  · rw [eq]
    change M = LinearMap.range (M.subtype.comp e.toLinearMap)
    rw [LinearMap.range_comp_of_range_eq_top M.subtype (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]

namespace Forest
variable [DecidableEq V]

/-- Every full-column-rank integer matrix supplies the stated compression
data. All singleton and two-term rows are eligible in the forest. -/
theorem data (hC : Injective C.mulVecLin) :
    ∃ S : Matrix (Retained C) (Retained C) ℤ, Data C (projection C) S := by
  obtain ⟨S,hs,hi⟩ := residual hC (onto C)
  exact ⟨S,onto C,contained C,hi,hs⟩

/-- A presentation with two generators per surviving component, using
the signed projection and the basis of the residual relations. -/
theorem reduced (hC : Injective C.mulVecLin) :
    ∃ S : Matrix (Retained C) (Retained C) ℤ,
      Data C (projection C) S ∧
      Nonempty (TorCok C ≃+ Cok Sᵀ) ∧
      Nonempty (TorCok (C * Cᵀ) ≃+
        Cok (Matrix.fromBlocks Sᵀ (-(projection C * (projection C)ᵀ)) 0 S)) ∧
      Nat.card (TorCok (C * Cᵀ)) = S.det.natAbs ^ 2 := by
  obtain ⟨S,h⟩ := data hC
  exact ⟨S,h,⟨h.torsion⟩,⟨h.equiv.symm⟩,h.gram_order⟩

end Forest
end
end TorsionRealization.Compression
