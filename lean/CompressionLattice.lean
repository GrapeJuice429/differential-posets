import TorsionPairing

/-!
# Compressing a full row lattice

Let P be an integral surjection whose kernel already lies in the row
lattice of C. Suppose the remaining row lattice has basis Sᵀ. We identify
the row quotient, derive full column rank of C, and describe the full
rational lattice R by the integral columns and Pᵀ S⁻¹.
-/
namespace TorsionRealization.Compression
open Matrix Function
noncomputable section

variable {B V I : Type*} [Fintype B] [Fintype V] [Fintype I]

/-- The input obtained after eliminating singleton and two-term relations.
No choice of spanning forest or of integral lifts is needed in the proof. -/
structure Data (C : Matrix B V ℤ) (P : Matrix I V ℤ) (S : Matrix I I ℤ) : Prop where
  onto : Surjective P.mulVecLin
  kernel : LinearMap.ker P.mulVecLin ≤ LinearMap.range Cᵀ.mulVecLin
  image : Submodule.map P.mulVecLin (LinearMap.range Cᵀ.mulVecLin) = LinearMap.range Sᵀ.mulVecLin
  full : Injective S.mulVecLin

namespace Data

variable {C : Matrix B V ℤ} {P : Matrix I V ℤ} {S : Matrix I I ℤ} (h : Data C P S)

include h in
theorem in_rows (v : V → ℤ) :
    cokMk Cᵀ v = 0 ↔ cokMk Sᵀ (P.mulVecLin v) = 0 := by
  rw [cokMk_zero_iff,cokMk_zero_iff]
  change v ∈ LinearMap.range Cᵀ.mulVecLin ↔ P.mulVecLin v ∈ LinearMap.range Sᵀ.mulVecLin
  rw [← h.image]
  constructor
  · exact fun hv => ⟨v,hv,rfl⟩
  · rintro ⟨w,hw,he⟩
    have hd : v-w ∈ LinearMap.range Cᵀ.mulVecLin := h.kernel (by
      rw [LinearMap.mem_ker,map_sub,he,sub_self])
    simpa using (LinearMap.range Cᵀ.mulVecLin).add_mem hd hw

/-- The transpose quotient after compression, with no primitivity condition on S. -/
def cok : Cok Cᵀ ≃+ Cok Sᵀ :=
  commonEquiv (cokMk Cᵀ) (cokMk_surjective _)
    ((cokMk Sᵀ).comp P.mulVecLin.toAddMonoidHom)
    ((cokMk_surjective _).comp h.onto) h.in_rows

@[simp] theorem cok_apply (v : V → ℤ) :
    h.cok (cokMk Cᵀ v) = cokMk Sᵀ (P.mulVecLin v) :=
  commonEquiv_apply _ _ _ _ _ _

include h in
theorem full_C : Injective C.mulVecLin := by
  letI := cokTranspose_finite h.full
  letI : Finite (Cok Cᵀ) := Finite.of_injective _ h.cok.injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (isOfFinAddOrder_of_finite (cokMk Cᵀ v))
  rw [← map_nsmul,cokMk_zero_iff] at hz
  obtain ⟨a,ha⟩ := hz
  apply dotProduct_self_eq_zero.mp
  apply nsmul_right_injective hn.ne'
  change n • (v ⬝ᵥ v) = n • (0 : ℤ)
  rw [← dotProduct_smul,← ha,Matrix.mulVecLin_apply,dotProduct_mulVec,vecMul_transpose,
    ← Matrix.mulVecLin_apply,hv,zero_dotProduct,smul_zero]

def torsion : TorCok C ≃+ Cok Sᵀ :=
  (torCokTranspose C h.full_C).trans h.cok

/-- Pull a column in the smaller dual lattice back by the transpose. -/
def pull : R S →+ R C :=
  ((ratMat Pᵀ).mulVecLin.toAddMonoidHom.comp (R S).subtype).codRestrict (R C) fun y => by
    rw [mem_R_iff]
    intro z
    change ratChar ((ratMat Pᵀ).mulVecLin y.val) (Cᵀ.mulVecLin z) = 0
    have he := (h.in_rows (Cᵀ.mulVecLin z)).mp (cokMk_mulVec _ _)
    obtain ⟨a,ha⟩ := (cokMk_zero_iff _ _).mp he
    rw [← ratChar_transpose,Matrix.transpose_transpose,← ha]
    exact (mem_R_iff S _).mp y.2 a

@[simp] theorem pull_coe (y : R S) :
    (h.pull y : V → ℚ) = (ratMat Pᵀ).mulVecLin y.val := rfl

@[simp] theorem pull_int (z : I → ℤ) :
    h.pull (intLift S z) = intLift C (Pᵀ.mulVecLin z) := by
  apply Subtype.ext
  rw [pull_coe,intLift_coe,intLift_coe,intVec_mulVec]

theorem pull_character (y : R S) (v : V → ℤ) :
    latticeChar C (h.pull y) (cokMk Cᵀ v) = latticeChar S y (h.cok (cokMk Cᵀ v)) := by
  rw [cok_apply,latticeChar_mk,latticeChar_mk,pull_coe,← ratChar_transpose,transpose_transpose]

theorem pull_integral_iff (y : R S) :
    h.pull y ∈ (intLift C).range ↔ y ∈ (intLift S).range := by
  rw [← latticeChar_zero,← latticeChar_zero]
  constructor
  · intro he
    apply AddMonoidHom.ext
    intro t
    obtain ⟨w,rfl⟩ := h.cok.surjective t
    obtain ⟨v,rfl⟩ := cokMk_surjective _ w
    rw [← pull_character,he,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply]
  · intro he
    apply AddMonoidHom.ext
    intro t
    obtain ⟨v,rfl⟩ := cokMk_surjective _ t
    rw [pull_character,he,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply]

include h in
theorem split (x : R C) : ∃ (z : V → ℤ) (y : R S), x = intLift C z + h.pull y := by
  obtain ⟨y,hy⟩ := latticeChar_surjective S ((latticeChar C x).comp h.cok.symm.toAddMonoidHom)
  have e : latticeChar C (h.pull y) = latticeChar C x := by
    apply AddMonoidHom.ext
    intro t
    obtain ⟨v,rfl⟩ := cokMk_surjective _ t
    rw [pull_character,hy,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
  have d : latticeChar C (x - h.pull y) = 0 := by rw [map_sub,e,sub_self]
  obtain ⟨z,hz⟩ := (latticeChar_zero _ _).mp d
  exact ⟨z,y,by rw [hz,sub_add_cancel]⟩


/-- For nonsingular S, a column of R S is uniquely specified by its
integral image under S. -/
def coordinates : R S ≃+ (I → ℤ) :=
  AddEquiv.ofBijective (rows S) ⟨rows_injective S h.full, by
    intro t
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (ratMat_injective h.full) (intVec t)
    let y : R S := ⟨x, (mem_R S x).mpr ⟨t,hx.symm⟩⟩
    exact ⟨y,intVec_injective ((rows_eq S y).trans hx)⟩⟩

@[simp] theorem coordinates_int (z : I → ℤ) :
    h.coordinates (intLift S z) = S.mulVecLin z := rows_intLift S z

def second : (I → ℤ) →+ R C := h.pull.comp h.coordinates.symm.toAddMonoidHom

@[simp] theorem second_S (z : I → ℤ) :
    h.second (S.mulVecLin z) = intLift C (Pᵀ.mulVecLin z) := by
  rw [second,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,← h.coordinates_int,
    AddEquiv.symm_apply_apply,pull_int]

theorem second_integral_iff (t : I → ℤ) :
    h.second t ∈ (intLift C).range ↔ ∃ z, S.mulVecLin z = t := by
  change h.pull (h.coordinates.symm t) ∈ _ ↔ _
  rw [pull_integral_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,by rw [← h.coordinates_int,hz,AddEquiv.apply_symm_apply]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,by rw [← h.coordinates_int,AddEquiv.symm_apply_apply]⟩

theorem generate (x : R C) : ∃ (z : V → ℤ) (t : I → ℤ), x = intLift C z + h.second t := by
  obtain ⟨z,y,e⟩ := h.split x
  refine ⟨z,h.coordinates y,?_⟩
  rw [second,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply,← e]

variable [DecidableEq I]

theorem second_coe (t : I → ℤ) :
    (h.second t : V → ℚ) = (ratMat Pᵀ * (ratMat S)⁻¹).mulVecLin (intVec t) := by
  have unit : IsUnit (ratMat S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp
      (ratMat_injective h.full))
  change (h.pull (h.coordinates.symm t) : V → ℚ) = _
  rw [pull_coe,Matrix.mulVecLin_mul,LinearMap.comp_apply]
  congr 1
  apply ratMat_injective h.full
  rw [← rows_eq,← LinearMap.comp_apply,← Matrix.mulVecLin_mul,Matrix.mul_nonsing_inv _ unit,
    Matrix.mulVecLin_one,LinearMap.id_apply]
  exact congrArg intVec (h.coordinates.apply_symm_apply _)

include h in
theorem lattice (x : V → ℚ) :
    x ∈ R C ↔ ∃ (z : V → ℤ) (t : I → ℤ),
      x = intVec z + (ratMat Pᵀ * (ratMat S)⁻¹).mulVecLin (intVec t) := by
  constructor
  · intro hx
    obtain ⟨z,t,e⟩ := h.generate ⟨x,hx⟩
    refine ⟨z,t,?_⟩
    rw [← h.second_coe]
    exact congrArg Subtype.val e
  · rintro ⟨z,t,rfl⟩
    rw [← h.second_coe]
    exact (intLift C z + h.second t).2

end Data
end
end TorsionRealization.Compression
