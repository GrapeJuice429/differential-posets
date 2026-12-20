import TorsionPairing
import Mathlib.Algebra.Module.ZMod

/-!
# Reduction modulo an arbitrary positive integer

For an injective integral matrix, `ker(C mod n)` identifies with the
`n`-torsion in its cokernel. Both are obtained by taking rational preimages
whose denominators divide `n`. This description also tracks the pairing.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

variable {B V W : Type*} (n : ℕ)

/-- Entrywise reduction of a column. -/
def modVec : (V → ℤ) →+ (V → ZMod n) := (Int.castAddHom _).compLeft V

@[simp] theorem modVec_apply (z : V → ℤ) (i : V) : modVec n z i = z i := rfl

theorem modVec_surjective : Surjective (modVec (V := V) n) := by
  intro x
  choose z hz using fun v => ZMod.intCast_surjective (x v)
  exact ⟨z, funext hz⟩

theorem modVec_zero (z : V → ℤ) : modVec n z = 0 ↔ ∃ w : V → ℤ, z = n • w := by
  constructor
  · intro hz
    have h (i : V) : (n : ℤ) ∣ z i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congr_fun hz i)
    choose w hw using h
    exact ⟨w, funext fun i => by rw [hw, Pi.smul_apply, nsmul_eq_mul]⟩
  · rintro ⟨w, rfl⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

/-- Entrywise reduction of a matrix. -/
def modMat (C : Matrix B V ℤ) : Matrix B V (ZMod n) := C.map (Int.castRingHom _)

@[simp] theorem modMat_apply (C : Matrix B V ℤ) (i : B) (j : V) :
    modMat n C i j = C i j := rfl

@[simp] theorem modMat_transpose (C : Matrix B V ℤ) :
    modMat n Cᵀ = (modMat n C)ᵀ := rfl

variable [Fintype V] (C : Matrix B V ℤ)

@[simp] theorem modMat_mul (D : Matrix V W ℤ) :
    modMat n (C * D) = modMat n C * modMat n D := Matrix.map_mul

theorem modVec_dot (x y : V → ℤ) :
    modVec n x ⬝ᵥ modVec n y = ((x ⬝ᵥ y : ℤ) : ZMod n) := by
  simp [dotProduct]

theorem modVec_mulVec (z : V → ℤ) :
    modVec n (C.mulVecLin z) = (modMat n C).mulVecLin (modVec n z) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- The kernel modulo `n`, over the actual residue ring. -/
abbrev modKernel := LinearMap.ker (modMat n C).mulVecLin

theorem modKernel_mem (z : V → ℤ) :
    modVec n z ∈ modKernel n C ↔ ∃ w : B → ℤ, C.mulVecLin z = n • w := by
  rw [LinearMap.mem_ker, ← modVec_mulVec, modVec_zero]

/-- A rational column whose denominator divides `n` belongs to `R` precisely
when its numerator solves the kernel equation modulo `n`. -/
theorem fraction_mem (hn : 0 < n) (z : V → ℤ) :
    (n : ℚ)⁻¹ • intVec z ∈ R C ↔ modVec n z ∈ modKernel n C := by
  rw [mem_R, modKernel_mem, map_smul, ← intVec_mulVec]
  apply exists_congr
  intro w
  rw [eq_inv_smul_iff₀ (Nat.cast_ne_zero.mpr hn.ne'), Nat.cast_smul_eq_nsmul,
    ← map_nsmul, intVec_injective.eq_iff, eq_comm]

/-- Subgroup of the dual lattice formed by the columns with denominator
dividing `n`. -/
def fractions : AddSubgroup (R C) :=
  (intLift C).range.comap (n • AddMonoidHom.id _)

theorem fractions_mem (x : R C) : x ∈ fractions n C ↔ ∃ z, intLift C z = n • x := Iff.rfl

private def numeratorAux (x : fractions n C) : V → ℤ :=
  ((fractions_mem n C x).1 x.2).choose

private theorem numeratorAux_eq (x : fractions n C) :
    intLift C (numeratorAux n C x) = n • (x : R C) :=
  ((fractions_mem n C x).1 x.2).choose_spec

/-- The integer column `n x`, for a fraction `x` having this allowed denominator. -/
def numerator : fractions n C →+ (V → ℤ) where
  toFun := numeratorAux n C
  map_zero' := by
    apply intLift_injective C
    rw [numeratorAux_eq, AddSubgroup.coe_zero, smul_zero, map_zero]
  map_add' x y := by
    apply intLift_injective C
    rw [numeratorAux_eq, AddSubgroup.coe_add, smul_add, map_add, numeratorAux_eq, numeratorAux_eq]

theorem numerator_eq (x : fractions n C) :
    intLift C (numerator n C x) = n • (x : R C) := numeratorAux_eq n C x

theorem intVec_numerator (x : fractions n C) :
    intVec (numerator n C x) = n • (x.val : V → ℚ) :=
  congr_arg Subtype.val (numerator_eq n C x)

theorem numerator_mem (x : fractions n C) : modVec n (numerator n C x) ∈ modKernel n C := by
  rw [modKernel_mem, ← rows_intLift, numerator_eq, map_nsmul]
  exact ⟨_, rfl⟩

/-- A rational preimage determines a residue column. -/
def reduceFraction : fractions n C →+ modKernel n C :=
  ((modVec n).comp (numerator n C)).codRestrict (modKernel n C) (numerator_mem n C)

@[simp] theorem reduceFraction_coe (x : fractions n C) :
    (reduceFraction n C x : V → ZMod n) = modVec n (numerator n C x) := rfl

theorem reduceFraction_surjective (hn : 0 < n) : Surjective (reduceFraction n C) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := modVec_surjective n y
  let x : R C := ⟨(n : ℚ)⁻¹ • intVec z, (fraction_mem n C hn z).2 hy⟩
  have hx : intLift C z = n • x := by
    apply Subtype.ext
    change intVec z = n • ((n : ℚ)⁻¹ • intVec z)
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  let a : fractions n C := ⟨x, (fractions_mem _ _ _).2 ⟨z, hx⟩⟩
  have ha : numerator n C a = z := intLift_injective C ((numerator_eq n C a).trans hx.symm)
  exact ⟨a, Subtype.ext (congr_arg (modVec n) ha)⟩

theorem reduceFraction_zero (hn : 0 < n) (x : fractions n C) :
    reduceFraction n C x = 0 ↔ x.val ∈ (intLift C).range := by
  rw [← Subtype.coe_inj, reduceFraction_coe, Submodule.coe_zero, modVec_zero]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, Subtype.ext ?_⟩
    apply nsmul_right_injective hn.ne'
    change n • intVec z = n • (x.val : V → ℚ)
    rw [← map_nsmul, ← hz, intVec_numerator]
  · rintro ⟨z, hz⟩
    exact ⟨z, intLift_injective C (by rw [numerator_eq, map_nsmul, hz])⟩

variable (hC : Injective C.mulVecLin)

include hC in
theorem fractions_iff (x : R C) :
    x ∈ fractions n C ↔ n • toT C x = 0 := by
  rw [← map_nsmul, toT_zero C hC]
  rfl

/-- Class of a fraction in the `n`-torsion subgroup of the integral cokernel. -/
def fractionT : fractions n C →+ AddSubgroup.torsionBy (TorCok C) (n : ℤ) :=
  ((toT C).comp (fractions n C).subtype).codRestrict _ fun x =>
    AddSubgroup.torsionBy.nsmul_iff.2 ((fractions_iff n C hC _).1 x.2)

@[simp] theorem fractionT_coe (x : fractions n C) :
    (fractionT n C hC x : TorCok C) = toT C x := rfl

theorem fractionT_surjective : Surjective (fractionT n C hC) := by
  rintro ⟨t, ht⟩
  obtain ⟨x, rfl⟩ := toT_surjective C t
  exact ⟨⟨x, (fractions_iff _ _ hC _).2 (AddSubgroup.torsionBy.nsmul_iff.mp ht)⟩, rfl⟩

/-- An injective matrix identifies the modular kernel with the corresponding
torsion subgroup. This holds for composite moduli as well as primes. -/
def kernelEquivTorsion (hn : 0 < n) :
    modKernel n C ≃+ AddSubgroup.torsionBy (TorCok C) (n : ℤ) :=
  commonEquiv (reduceFraction n C) (reduceFraction_surjective n C hn)
    (fractionT n C hC) (fractionT_surjective n C hC) (by
      intro x
      rw [reduceFraction_zero n C hn, ← Subtype.coe_inj (a := fractionT n C hC x),
        fractionT_coe, AddSubgroup.coe_zero, toT_zero C hC])

end
end TorsionRealization
