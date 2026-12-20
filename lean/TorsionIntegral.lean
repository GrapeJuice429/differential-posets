import TorsionDual
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rational saturation of the image of an integral matrix

An integral column represents torsion in the cokernel precisely when it belongs
to the rational image. In particular injectivity of a matrix implies finiteness
of the cokernel of its transpose.
-/

namespace TorsionRealization

noncomputable section
open Matrix Function

variable {B V W : Type*}

/-- Entrywise inclusion of the integral lattice in its rational span. -/
def intVec : (V → ℤ) →+ (V → ℚ) := (Int.castAddHom ℚ).compLeft V

@[simp] theorem intVec_apply (x : V → ℤ) (v : V) : intVec x v = x v := rfl

theorem intVec_injective : Injective (intVec (V := V)) := by
  intro x y h
  funext v
  exact Int.cast_injective (congr_fun h v : (x v : ℚ) = y v)

@[simp] theorem intVec_single [DecidableEq V] (i : V) (z : ℤ) :
    intVec (Pi.single i z) = Pi.single i (z : ℚ) := by
  ext j
  simp [Pi.single_apply]

/-- Extension of an integral matrix to the rationals. -/
def ratMat (C : Matrix B V ℤ) : Matrix B V ℚ := C.map (Int.castRingHom ℚ)

@[simp] theorem ratMat_apply (C : Matrix B V ℤ) (i : B) (j : V) :
    ratMat C i j = C i j := rfl

@[simp] theorem ratMat_transpose (C : Matrix B V ℤ) :
    ratMat Cᵀ = (ratMat C)ᵀ := rfl

variable [Fintype V]

@[simp] theorem ratMat_mul (C : Matrix B V ℤ) (D : Matrix V W ℤ) :
    ratMat (C * D) = ratMat C * ratMat D := Matrix.map_mul

theorem intVec_dot (x y : V → ℤ) : intVec x ⬝ᵥ intVec y = ((x ⬝ᵥ y : ℤ) : ℚ) := by
  simp [dotProduct]

theorem intVec_mulVec (C : Matrix B V ℤ) (x : V → ℤ) :
    intVec (C.mulVecLin x) = (ratMat C).mulVecLin (intVec x) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Simultaneous clearing of the finitely many coordinate denominators. -/
theorem clear_denominators (x : V → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ v : V → ℤ, intVec v = n • x := by
  let n := ∏ i, (x i).den
  have hd (i : V) : (x i).den ∣ n :=
    Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  choose a ha using hd
  refine ⟨n, Finset.prod_pos fun i _ => (x i).den_pos,
    fun i => a i * (x i).num, ?_⟩
  funext i
  rw [intVec_apply, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ha i,
    Nat.cast_mul, mul_comm ((x i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- The quotient homomorphism on integral columns. -/
def cokMk (C : Matrix B V ℤ) : (B → ℤ) →+ Cok C :=
  (LinearMap.range C.mulVecLin).mkQ.toAddMonoidHom

theorem cokMk_surjective (C : Matrix B V ℤ) : Surjective (cokMk C) :=
  Submodule.mkQ_surjective _

theorem cokMk_zero_iff (C : Matrix B V ℤ) (w : B → ℤ) :
    cokMk C w = 0 ↔ ∃ z, C.mulVecLin z = w :=
  Submodule.Quotient.mk_eq_zero _

@[simp] theorem cokMk_mulVec (C : Matrix B V ℤ) (x : V → ℤ) :
    cokMk C (C.mulVecLin x) = 0 := (cokMk_zero_iff _ _).2 ⟨x, rfl⟩

/-- Finite order in a column quotient is detected by rational solvability. -/
theorem cokMk_torsion_iff (C : Matrix B V ℤ) (w : B → ℤ) :
    cokMk C w ∈ AddCommGroup.torsion (Cok C) ↔
      ∃ x : V → ℚ, (ratMat C).mulVecLin x = intVec w := by
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [← map_nsmul, cokMk_zero_iff] at h
    obtain ⟨z, hz⟩ := h
    refine ⟨(n : ℚ)⁻¹ • intVec z, ?_⟩
    rw [map_smul, ← intVec_mulVec, hz, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn, z, hz⟩ := clear_denominators x
    refine ⟨n, hn, ?_⟩
    rw [← map_nsmul, cokMk_zero_iff]
    refine ⟨z, intVec_injective ?_⟩
    rw [intVec_mulVec, hz, map_nsmul, hx, map_nsmul]

theorem ratMat_injective {C : Matrix B V ℤ} (h : Injective C.mulVecLin) :
    Injective (ratMat C).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, hn, z, hz⟩ := clear_denominators x
  have hz0 : z = 0 := by
    apply h
    apply intVec_injective
    rw [intVec_mulVec, hz, map_nsmul, hx, smul_zero, map_zero, map_zero]
  apply nsmul_right_injective hn.ne'
  change n • x = n • (0 : V → ℚ)
  rw [← hz, hz0, map_zero, smul_zero]

variable [Fintype B]

theorem torCok_finite (C : Matrix B V ℤ) : Finite (TorCok C) := by
  letI : Module.Finite ℤ (TorCok C) :=
    Module.Finite.of_injective (AddCommGroup.torsion (Cok C)).subtype.toIntLinearMap
      Subtype.val_injective
  apply Module.finite_of_fg_torsion
  apply AddMonoid.isTorsion_iff_isTorsion_int.mp
  intro x
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion _ _).1 x.property)
  exact ⟨n, hn, Subtype.ext hx⟩

theorem ratMat_transpose_surjective {C : Matrix B V ℤ} (h : Injective C.mulVecLin) :
    Surjective (ratMat Cᵀ).mulVecLin := by
  have hi : Injective ((ratMat C)ᵀ * ratMat C).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact ratMat_injective h
  intro y
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi y
  rw [Matrix.mulVecLin_mul, LinearMap.comp_apply] at hx
  exact ⟨_, hx⟩

theorem cokTranspose_finite {C : Matrix B V ℤ} (h : Injective C.mulVecLin) : Finite (Cok Cᵀ) := by
  apply Module.finite_of_fg_torsion
  apply AddMonoid.isTorsion_iff_isTorsion_int.mp
  intro y
  obtain ⟨z, rfl⟩ := cokMk_surjective _ y
  exact (cokMk_torsion_iff _ _).2 (ratMat_transpose_surjective h (intVec z))

end
end TorsionRealization
