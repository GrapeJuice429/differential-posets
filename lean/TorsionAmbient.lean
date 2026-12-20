import TorsionPairing

/-! # The three lattices in the ambient rational space

For equation (4) we test integral duality on every rational vector, including
vectors whose image under C need not be integral. The saturated image identity
is stated as an equality of subsets of the rational space.
-/
namespace TorsionRealization.Ambient
open Matrix Function
noncomputable section

variable {B V : Type*} [Fintype B] [Fintype V]

def dual (S : Set (V → ℚ)) : Set (V → ℚ) :=
  {x | ∀ y ∈ S, ∃ m : ℤ, (m : ℚ) = x ⬝ᵥ y}

def integral (V : Type*) : Set (V → ℚ) := Set.range intVec

def rowLattice (C : Matrix B V ℤ) : Set (V → ℚ) :=
  Set.range fun z => intVec (Cᵀ.mulVecLin z)

lemma self_dual : dual (integral V) = integral V := by
  ext x
  change (∀ y ∈ Set.range intVec, ∃ m : ℤ, (m : ℚ) = x ⬝ᵥ y) ↔ ∃ z, intVec z = x
  rw [← ratChar_zero]
  constructor
  · exact fun h z => (qz_zero_iff _).mpr (h _ ⟨z,rfl⟩)
  · rintro h _ ⟨z,rfl⟩
    exact (qz_zero_iff _).mp (h z)

variable (C : Matrix B V ℤ)

theorem row_dual : dual (rowLattice C) = (R C : Set (V → ℚ)) := by
  ext x
  rw [SetLike.mem_coe,mem_R_iff]
  constructor
  · exact fun h z => (qz_zero_iff _).mpr (h _ ⟨z,rfl⟩)
  · rintro h _ ⟨z,rfl⟩
    exact (qz_zero_iff _).mp (h z)

omit [Fintype B] in
lemma middle : integral V ⊆ (R C : Set (V → ℚ)) := by
  rintro _ ⟨z,rfl⟩
  exact (intLift C z).property

theorem reverse_dual (hC : Injective C.mulVecLin) :
    dual (R C : Set (V → ℚ)) = rowLattice C := by
  ext x
  constructor
  · intro hx
    have ix : x ∈ integral V := by
      rw [← self_dual]
      exact fun y hy => hx _ (middle C hy)
    obtain ⟨z,rfl⟩ := ix
    have hz : intLift C z ∈ L C := (latticeForm_zero C hC _).mp
      (fun y => (qz_zero_iff _).mpr (hx _ y.property))
    obtain ⟨w,hw⟩ := hz
    exact ⟨w,congrArg Subtype.val hw⟩
  rintro ⟨w,rfl⟩ y hy
  exact (qz_zero_iff _).mp ((latticeForm_zero C hC (intLift C (Cᵀ.mulVecLin w))).mpr
    ⟨w,rfl⟩ ⟨y,hy⟩)

theorem same_image (hC : Injective C.mulVecLin) :
    LinearMap.range (ratMat (C * Cᵀ)).mulVecLin = LinearMap.range (ratMat C).mulVecLin := by
  rw [ratMat_mul,mulVecLin_mul,LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (ratMat_transpose_surjective hC),Submodule.map_top]

omit [Fintype B] in
theorem saturated :
    (LinearMap.range (ratMat C).mulVecLin : Set (B → ℚ)) ∩ integral B =
      Set.range (fun x : R C => (ratMat C).mulVecLin x) := by
  ext y
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨z,hz⟩⟩
    exact ⟨⟨x,(mem_R C _).mpr ⟨z,hz⟩⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨⟨x,rfl⟩,(mem_R C _).mp x.property⟩

end
end TorsionRealization.Ambient
