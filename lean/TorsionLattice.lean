import TorsionIntegral
import TorsionDescent

/-!
# The two torsion groups as quotients of the dual lattice

Here `R C` is the lattice of rational columns `x` for which `Cx` is integral.
The maps `toT` and `toG` send such a column to the class of `Cx`, respectively
modulo `Cℤᵐ` and modulo `CCᵀℤᴹ`. Their kernels are the two lattices appearing
in (4). The image of the integers under `toG` is the marked subgroup.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

variable {B V : Type*} [Fintype V] (C : Matrix B V ℤ)

/-- The dual of the row lattice, inside the rational column space. -/
def R : AddSubgroup (V → ℚ) :=
  intVec.range.comap (ratMat C).mulVecLin.toAddMonoidHom

theorem mem_R (x : V → ℚ) : x ∈ R C ↔ ∃ w : B → ℤ, intVec w = (ratMat C).mulVecLin x :=
  Iff.rfl

/-- The inclusion of the middle lattice `ℤᵐ` into `R`. -/
def intLift : (V → ℤ) →+ R C :=
  intVec.codRestrict (R C) fun z => ⟨C.mulVecLin z, intVec_mulVec C z⟩

@[simp] theorem intLift_coe (z : V → ℤ) : (intLift C z : V → ℚ) = intVec z := rfl

theorem intLift_injective : Injective (intLift C) := fun _ _ h =>
  intVec_injective (congr_arg Subtype.val h)

private def rowsAux (x : R C) : B → ℤ := ((mem_R C _).1 x.2).choose

private theorem rowsAux_eq (x : R C) :
    intVec (rowsAux C x) = (ratMat C).mulVecLin x := ((mem_R C _).1 x.2).choose_spec

/-- The integral vector `Cx` represented by a point of the dual lattice. -/
def rows : R C →+ (B → ℤ) where
  toFun := rowsAux C
  map_zero' := by
    apply intVec_injective
    rw [rowsAux_eq, AddSubgroup.coe_zero, map_zero, map_zero]
  map_add' x y := by
    apply intVec_injective
    rw [rowsAux_eq, AddSubgroup.coe_add, map_add, map_add, rowsAux_eq, rowsAux_eq]

theorem rows_eq (x : R C) : intVec (rows C x) = (ratMat C).mulVecLin x := rowsAux_eq C x

@[simp] theorem rows_intLift (z : V → ℤ) : rows C (intLift C z) = C.mulVecLin z := by
  apply intVec_injective
  rw [rows_eq, intLift_coe, intVec_mulVec]

theorem rows_injective (hC : Injective C.mulVecLin) : Injective (rows C) := by
  intro x y h
  apply Subtype.ext
  apply ratMat_injective hC
  rw [← rows_eq, ← rows_eq, h]

/-- The map onto the torsion of the first cokernel in (4). -/
def toT : R C →+ TorCok C :=
  ((cokMk C).comp (rows C)).codRestrict (AddCommGroup.torsion _) fun x =>
    (cokMk_torsion_iff C _).2 ⟨x, (rows_eq C x).symm⟩

@[simp] theorem toT_coe (x : R C) : (toT C x : Cok C) = cokMk C (rows C x) := rfl

theorem toT_surjective : Surjective (toT C) := by
  rintro ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := cokMk_surjective _ y
  obtain ⟨x, hx⟩ := (cokMk_torsion_iff _ _).1 hy
  let a : R C := ⟨x, (mem_R C x).2 ⟨w, hx.symm⟩⟩
  have ha : rows C a = w := intVec_injective ((rows_eq C a).trans hx)
  refine ⟨a, Subtype.ext ?_⟩
  exact congr_arg (cokMk C) ha

theorem toT_zero (hC : Injective C.mulVecLin) (x : R C) :
    toT C x = 0 ↔ x ∈ (intLift C).range := by
  rw [← Subtype.coe_inj, toT_coe, AddSubgroup.coe_zero, cokMk_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, rows_injective C hC ((rows_intLift C z).trans hz)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, (rows_intLift C z).symm⟩

/-- `T ≃ R/ℤᵐ` in equation (4). -/
def torCokQuotient (hC : Injective C.mulVecLin) :
    TorCok C ≃+ (R C ⧸ (intLift C).range) :=
  commonEquiv (toT C) (toT_surjective C) (QuotientAddGroup.mk' _)
    (QuotientAddGroup.mk'_surjective _) fun x =>
      (toT_zero C hC x).trans (QuotientAddGroup.eq_zero_iff x).symm

variable [Fintype B]

/-- The row lattice `L = Cᵀ ℤᴹ`, as a subgroup of `R`. -/
def L : AddSubgroup (R C) := ((intLift C).comp Cᵀ.mulVecLin.toAddMonoidHom).range

theorem mem_L (x : R C) : x ∈ L C ↔ ∃ z, intLift C (Cᵀ.mulVecLin z) = x := Iff.rfl

variable (hC : Injective C.mulVecLin)

/-- The map onto the torsion of the second cokernel in (4). -/
def toG : R C →+ TorCok (C * Cᵀ) :=
  ((cokMk (C * Cᵀ)).comp (rows C)).codRestrict (AddCommGroup.torsion _) fun x =>
    (cokMk_torsion_iff _ _).2 (by
      obtain ⟨z, hz⟩ := ratMat_transpose_surjective hC x
      refine ⟨z, ?_⟩
      rw [ratMat_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply, hz]
      exact (rows_eq C x).symm)

@[simp] theorem toG_coe (x : R C) :
    (toG C hC x : Cok (C * Cᵀ)) = cokMk (C * Cᵀ) (rows C x) := rfl

theorem toG_surjective : Surjective (toG C hC) := by
  rintro ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := cokMk_surjective _ y
  obtain ⟨z, hz⟩ := (cokMk_torsion_iff _ _).1 hy
  rw [ratMat_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply] at hz
  let x : R C := ⟨(ratMat Cᵀ).mulVecLin z, (mem_R C _).2 ⟨w, hz.symm⟩⟩
  have hx : rows C x = w := intVec_injective ((rows_eq C x).trans hz)
  refine ⟨x, Subtype.ext ?_⟩
  exact congr_arg (cokMk (C * Cᵀ)) hx

theorem toG_zero (x : R C) : toG C hC x = 0 ↔ x ∈ L C := by
  rw [← Subtype.coe_inj, toG_coe, AddSubgroup.coe_zero, cokMk_zero_iff, mem_L,
    Matrix.mulVecLin_mul]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, rows_injective C hC ((rows_intLift C _).trans hz)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, (rows_intLift C _).symm⟩

/-- `G ≃ R/L` in equation (4). -/
def gramQuotient : TorCok (C * Cᵀ) ≃+ (R C ⧸ L C) :=
  commonEquiv (toG C hC) (toG_surjective C hC) (QuotientAddGroup.mk' _)
    (QuotientAddGroup.mk'_surjective _) fun x =>
      (toG_zero C hC x).trans (QuotientAddGroup.eq_zero_iff x).symm

theorem toG_intLift_zero (z : V → ℤ) :
    toG C hC (intLift C z) = 0 ↔ cokMk Cᵀ z = 0 := by
  rw [toG_zero, mem_L, cokMk_zero_iff]
  exact exists_congr fun _ => (intLift_injective C).eq_iff

/-- The canonical injection of the transpose cokernel into `G`. -/
def markMap : Cok Cᵀ →+ TorCok (C * Cᵀ) :=
  descend (cokMk Cᵀ) (cokMk_surjective _) ((toG C hC).comp (intLift C))
    fun z => (toG_intLift_zero C hC z).mpr

@[simp] theorem markMap_mk (z : V → ℤ) :
    markMap C hC (cokMk Cᵀ z) = toG C hC (intLift C z) := by
  rw [markMap, descend_apply, AddMonoidHom.comp_apply]

theorem markMap_injective : Injective (markMap C hC) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨z, rfl⟩ := cokMk_surjective _ y
  rw [markMap_mk, toG_intLift_zero]
  exact id

theorem toG_mem_mark (x : R C) :
    toG C hC x ∈ (markMap C hC).range ↔ x ∈ (intLift C).range := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := cokMk_surjective _ y
    rw [markMap_mk, ← sub_eq_zero, ← map_sub, toG_zero, mem_L] at hy
    obtain ⟨a, ha⟩ := hy
    exact ⟨z - Cᵀ.mulVecLin a, by rw [map_sub, ha, sub_sub_cancel]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, markMap_mk C hC z⟩

end
end TorsionRealization
