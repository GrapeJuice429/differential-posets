import TorsionLattice

/-!
# The marked discriminant pairing

We prove `R = L#` and `R# = L` using finite duality, identify the torsion
of an injective integral matrix with the cokernel of its transpose, and
construct the perfect pairing on the torsion of `CCᵀ` itself.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

variable {B V A : Type*} [Fintype V]

/-- Equality of homomorphisms out of an integral column lattice on its basis. -/
theorem int_hom_ext [DecidableEq V] [AddCommGroup A] {f g : (V → ℤ) →+ A}
    (h : ∀ v, f (Pi.single v 1) = g (Pi.single v 1)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  have hx : ∑ i, x i • (Pi.single i (1 : ℤ) : V → ℤ) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul, h]

/-- Pairing with a fixed rational column, reduced modulo the integers. -/
def ratChar (x : V → ℚ) : (V → ℤ) →+ QZ where
  toFun z := qz (x ⬝ᵥ intVec z)
  map_zero' := by simp
  map_add' a b := by rw [map_add, dotProduct_add, map_add]

@[simp] theorem ratChar_single [DecidableEq V] (x : V → ℚ) (v : V) :
    ratChar x (Pi.single v 1) = qz (x v) := by
  change qz (x ⬝ᵥ intVec _) = _
  rw [intVec_single, Int.cast_one, dotProduct_single_one]

theorem ratChar_zero (x : V → ℚ) :
    (∀ z, ratChar x z = 0) ↔ ∃ z, intVec z = x := by
  classical
  constructor
  · intro h
    have hz (i : V) : ∃ m : ℤ, (m : ℚ) = x i := by
      rw [← qz_zero_iff, ← ratChar_single]
      exact h _
    choose z hz using hz
    exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩ w
    change qz (intVec z ⬝ᵥ intVec w) = 0
    rw [intVec_dot, qz_int]

variable [Fintype B] (C : Matrix B V ℤ)

/-- Adjointness holds integrally after reduction modulo one. -/
theorem ratChar_transpose (x : V → ℚ) (z : B → ℤ) :
    ratChar x (Cᵀ.mulVecLin z) = ratChar ((ratMat C).mulVecLin x) z := by
  change qz (x ⬝ᵥ intVec _) = qz (_ ⬝ᵥ intVec _)
  rw [intVec_mulVec, ratMat_transpose, Matrix.mulVecLin_apply, dotProduct_mulVec,
    vecMul_transpose, Matrix.mulVecLin_apply]

/-- `R` is precisely the integral dual of the row lattice. -/
theorem mem_R_iff (x : V → ℚ) :
    x ∈ R C ↔ ∀ z, ratChar x (Cᵀ.mulVecLin z) = 0 := by
  simp_rw [ratChar_transpose]
  exact (mem_R C x).trans (ratChar_zero _).symm

/-- A rational lift of the values of a transpose-cokernel character belongs to `R`. -/
theorem lift_mem_R [DecidableEq V] (χ : Cok Cᵀ →+ QZ) (x : V → ℚ)
    (hx : ∀ v, qz (x v) = χ (cls C v)) : x ∈ R C := by
  have h : ratChar x = χ.comp (cokMk Cᵀ) :=
    int_hom_ext fun v => (ratChar_single x v).trans (hx v)
  rw [mem_R_iff]
  intro z
  rw [h, AddMonoidHom.comp_apply, cokMk_mulVec, map_zero]

/-- Reduction of a dual-lattice column gives a character of the row quotient. -/
def latticeChar : R C →+ Cok Cᵀ →+ QZ where
  toFun x := descend (cokMk Cᵀ) (cokMk_surjective _) (ratChar x) (by
    intro z hz
    obtain ⟨a, rfl⟩ := (cokMk_zero_iff _ _).1 hz
    exact (mem_R_iff C _).1 x.2 a)
  map_zero' := by
    ext y
    obtain ⟨z, rfl⟩ := cokMk_surjective _ y
    rw [descend_apply, AddMonoidHom.zero_apply]
    exact (ratChar_zero _).2 ⟨0, map_zero _⟩ z
  map_add' x y := by
    ext t
    obtain ⟨z, rfl⟩ := cokMk_surjective _ t
    rw [AddMonoidHom.add_apply, descend_apply, descend_apply, descend_apply]
    change qz (((x : V → ℚ) + (y : V → ℚ)) ⬝ᵥ intVec z) =
      qz ((x : V → ℚ) ⬝ᵥ intVec z) + qz ((y : V → ℚ) ⬝ᵥ intVec z)
    rw [add_dotProduct, map_add]

@[simp] theorem latticeChar_mk (x : R C) (z : V → ℤ) :
    latticeChar C x (cokMk Cᵀ z) = ratChar x z := by
  simp [latticeChar]

@[simp] theorem latticeChar_cls [DecidableEq V] (x : R C) (v : V) :
    latticeChar C x (cls C v) = qz (x.val v) := by
  exact (latticeChar_mk C x (Pi.single v 1)).trans (ratChar_single _ v)

theorem latticeChar_ext [DecidableEq V] {χ ψ : Cok Cᵀ →+ QZ}
    (h : ∀ v, χ (cls C v) = ψ (cls C v)) : χ = ψ := by
  have h' : χ.comp (cokMk Cᵀ) = ψ.comp (cokMk Cᵀ) := int_hom_ext h
  ext t
  obtain ⟨z, rfl⟩ := cokMk_surjective _ t
  exact DFunLike.congr_fun h' z

theorem latticeChar_surjective : Surjective (latticeChar C) := by
  classical
  intro χ
  choose x hx using fun v : V => qz_surjective (χ (cls C v))
  let a : R C := ⟨x, lift_mem_R C χ x hx⟩
  exact ⟨a, latticeChar_ext C fun i => (latticeChar_cls C a i).trans (hx i)⟩

theorem latticeChar_zero (x : R C) :
    latticeChar C x = 0 ↔ x ∈ (intLift C).range := by
  constructor
  · intro h
    have h' (z : V → ℤ) : ratChar x z = 0 := by
      rw [← latticeChar_mk C x, h, AddMonoidHom.zero_apply]
    obtain ⟨z, hz⟩ := (ratChar_zero (x : V → ℚ)).1 h'
    exact ⟨z, Subtype.ext hz⟩
  · rintro ⟨z, rfl⟩
    ext t
    obtain ⟨w, rfl⟩ := cokMk_surjective _ t
    rw [latticeChar_mk]
    exact (ratChar_zero _).2 ⟨z, rfl⟩ w

variable (hC : Injective C.mulVecLin)

/-- The canonical duality between `T` and `H`. -/
def torDual : TorCok C ≃+ (Cok Cᵀ →+ QZ) :=
  commonEquiv (toT C) (toT_surjective C) (latticeChar C) (latticeChar_surjective C)
    fun x => (toT_zero C hC x).trans (latticeChar_zero C x).symm

@[simp] theorem torDual_toT (x : R C) : torDual C hC (toT C x) = latticeChar C x := by
  rw [torDual, commonEquiv_apply]

/-- Transposing preserves the torsion invariants, here for a full-column-rank matrix. -/
def torCokTranspose : TorCok C ≃+ Cok Cᵀ := by
  letI := cokTranspose_finite hC
  exact (torDual C hC).trans (dual_equiv _).some

/-- The rational dot product reduced modulo one on the dual lattice. -/
def latticeForm : R C →+ R C →+ QZ where
  toFun x := {
    toFun y := qz ((x : V → ℚ) ⬝ᵥ (y : V → ℚ))
    map_zero' := by simp
    map_add' y z := by rw [AddSubgroup.coe_add, dotProduct_add, map_add] }
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp [add_dotProduct]

omit [Fintype B] in
theorem latticeForm_apply (x y : R C) :
    latticeForm C x y = qz ((x : V → ℚ) ⬝ᵥ (y : V → ℚ)) := rfl

omit [Fintype B] in
theorem latticeForm_symm (x y : R C) : latticeForm C x y = latticeForm C y x := by
  rw [latticeForm_apply, latticeForm_apply, dotProduct_comm]

theorem latticeForm_intLift (x : R C) (z : V → ℤ) :
    latticeForm C x (intLift C z) = latticeChar C x (cokMk Cᵀ z) := by
  rw [latticeChar_mk]
  rfl

include hC in
/-- The radical on `R` is exactly `L`, proving the reverse integral duality. -/
theorem latticeForm_zero (x : R C) :
    (∀ y, latticeForm C x y = 0) ↔ x ∈ L C := by
  constructor
  · intro hx
    have hchar : latticeChar C x = 0 := by
      ext t
      obtain ⟨z, rfl⟩ := cokMk_surjective _ t
      rw [← latticeForm_intLift, hx, AddMonoidHom.zero_apply]
    obtain ⟨z, rfl⟩ := (latticeChar_zero C _).1 hchar
    letI := cokTranspose_finite hC
    have hz : cokMk Cᵀ z = 0 := by
      apply eq_zero_of_dual
      intro χ
      obtain ⟨y, rfl⟩ := latticeChar_surjective C χ
      rw [← latticeForm_intLift, latticeForm_symm, hx]
    exact (toG_zero C hC _).1 ((toG_intLift_zero C hC z).2 hz)
  · rintro ⟨z, rfl⟩ y
    change latticeForm C (intLift C (Cᵀ.mulVecLin z)) y = 0
    rw [latticeForm_symm, latticeForm_intLift, cokMk_mulVec, map_zero]

/-- The canonical pairing on the actual torsion subgroup of `coker(CCᵀ)`. -/
def gramForm : TorCok (C * Cᵀ) →+ TorCok (C * Cᵀ) →+ QZ :=
  descendForm (toG C hC) (toG_surjective C hC) (latticeForm C) (latticeForm_symm C)
    fun x hx => (latticeForm_zero C hC x).2 ((toG_zero C hC x).1 hx)

@[simp] theorem gramForm_toG (x y : R C) :
    gramForm C hC (toG C hC x) (toG C hC y) = latticeForm C x y := by
  rw [gramForm, descendForm_apply]

@[simp] theorem gramForm_markMap (x : R C) (z : Cok Cᵀ) :
    gramForm C hC (toG C hC x) (markMap C hC z) = latticeChar C x z := by
  obtain ⟨z, rfl⟩ := cokMk_surjective _ z
  rw [markMap_mk, gramForm_toG, latticeForm_intLift]

/-- Necessity in the realization theorem. -/
def gramMarked : Marked (TorCok (C * Cᵀ)) where
  form := gramForm C hC
  symm a b := by
    obtain ⟨x, rfl⟩ := toG_surjective C hC a
    obtain ⟨y, rfl⟩ := toG_surjective C hC b
    rw [gramForm_toG, gramForm_toG, latticeForm_symm]
  perfect := by
    letI := torCok_finite (C * Cᵀ)
    apply perfect_of_injective
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := toG_surjective C hC a
    rw [toG_zero, ← latticeForm_zero C hC]
    intro y
    rw [← gramForm_toG C hC, ha, AddMonoidHom.zero_apply]
  H := (markMap C hC).range
  self_perp a := by
    obtain ⟨x, rfl⟩ := toG_surjective C hC a
    rw [toG_mem_mark, ← latticeChar_zero]
    constructor
    · rintro hx ⟨_, z, rfl⟩
      rw [gramForm_markMap, hx, AddMonoidHom.zero_apply]
    · intro hx
      ext z
      rw [← gramForm_markMap C hC]
      exact hx ⟨_, z, rfl⟩

/-- The specified subgroup is the transpose cokernel, by the integral-lattice map. -/
def markEquiv : Cok Cᵀ ≃+ (gramMarked C hC).H :=
  AddEquiv.ofBijective (markMap C hC).rangeRestrict
    ⟨fun _ _ h => markMap_injective C hC (congr_arg Subtype.val h),
      (markMap C hC).rangeRestrict_surjective⟩

include hC in
/-- The Gram torsion has square order with the expected square root. -/
theorem gram_card : Nat.card (TorCok (C * Cᵀ)) = Nat.card (TorCok C) ^ 2 := by
  letI := torCok_finite (C * Cᵀ)
  rw [(gramMarked C hC).card, ← Nat.card_congr (markEquiv C hC).toEquiv,
    Nat.card_congr (torCokTranspose C hC).toEquiv]

end
end TorsionRealization
