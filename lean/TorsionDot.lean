import TorsionModular

/-!
# The dot pairing on the modular kernel

On fractions with denominator `n`, multiplying the Gram pairing by `n`
gives the standard character applied to the dot product of the numerator
residues. When `n` kills the first torsion group, the image of the restricted
dot pairing therefore identifies with `nG`.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

variable {B V : Type*} [Fintype V] (n : ℕ) (C : Matrix B V ℤ)

/-- The ordinary dot product restricted to both arguments in `ker(C mod n)`. -/
def kernelDot : modKernel n C →ₗ[ZMod n] (modKernel n C →ₗ[ZMod n] ZMod n) where
  toFun x := {
    toFun y := (x : V → ZMod n) ⬝ᵥ (y : V → ZMod n)
    map_add' y z := by rw [Submodule.coe_add, dotProduct_add]
    map_smul' a y := by rw [Submodule.coe_smul, dotProduct_smul, RingHom.id_apply] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp [add_dotProduct]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    simp [smul_dotProduct]

@[simp] theorem kernelDot_apply (x y : modKernel n C) :
    kernelDot n C x y = (x : V → ZMod n) ⬝ᵥ (y : V → ZMod n) := rfl

/-- The rank of the restricted dot product. -/
def kernelDotRank : ℕ := Module.finrank (ZMod n) (LinearMap.range (kernelDot n C))

/-- Multiplication by a natural number as an additive homomorphism. -/
def times (n : ℕ) (G : Type*) [AddCommGroup G] : G →+ G := n • AddMonoidHom.id _

@[simp] theorem times_apply {G : Type*} [AddCommGroup G] (x : G) : times n G x = n • x := rfl

variable [Fintype B] (hC : Injective C.mulVecLin)

theorem zchar_kernelDot (hn : 0 < n) (x y : fractions n C) :
    zchar n (kernelDot n C (reduceFraction n C x) (reduceFraction n C y)) =
      n • gramForm C hC (toG C hC x) (toG C hC y) := by
  rw [kernelDot_apply, reduceFraction_coe, reduceFraction_coe, modVec_dot, zchar_int,
    ← intVec_dot, intVec_numerator, intVec_numerator, smul_dotProduct, dotProduct_smul,
    gramForm_toG, latticeForm_apply, ← map_nsmul, nsmul_eq_mul, mul_comm (n : ℚ),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

variable (hT : ∀ t : TorCok C, n • t = 0)

include hT in
theorem fractionG_surjective :
    Surjective ((toG C hC).comp (fractions n C).subtype) := by
  intro g
  obtain ⟨x, rfl⟩ := toG_surjective C hC g
  exact ⟨⟨x, (fractions_iff n C hC x).2 (hT _)⟩, rfl⟩

include hT in
theorem kernelDot_zero_iff (hn : 0 < n) (x : fractions n C) :
    kernelDot n C (reduceFraction n C x) = 0 ↔ n • toG C hC x = 0 := by
  constructor
  · intro hx
    apply (gramMarked C hC).detect_zero
    intro g
    obtain ⟨y, rfl⟩ := fractionG_surjective n C hC hT g
    change gramForm C hC (n • toG C hC x) (toG C hC y) = 0
    rw [map_nsmul, AddMonoidHom.nsmul_apply, ← zchar_kernelDot n C hC hn, hx,
      LinearMap.zero_apply, map_zero]
  · intro hx
    apply LinearMap.ext
    intro u
    obtain ⟨y, rfl⟩ := reduceFraction_surjective n C hn u
    apply zchar_injective hn
    rw [zchar_kernelDot n C hC hn, ← AddMonoidHom.nsmul_apply, ← map_nsmul, hx,
      map_zero, AddMonoidHom.zero_apply, LinearMap.zero_apply, map_zero]

/-- A version of the rank comparison valid over composite residue rings:
the image of the kernel pairing is isomorphic to the group of multiples. -/
def kernelDotEquiv (hn : 0 < n) :
    LinearMap.range (kernelDot n C) ≃+ (times n (TorCok (C * Cᵀ))).range := by
  let f := (kernelDot n C).rangeRestrict.toAddMonoidHom
  let g := (times n (TorCok (C * Cᵀ))).rangeRestrict
  have hf : Surjective f := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  refine commonEquiv (S := ↥(fractions n C)) (G := ↥(LinearMap.range (kernelDot n C)))
    (G' := ↥(times n (TorCok (C * Cᵀ))).range) (f.comp (reduceFraction n C)) (hf.comp (reduceFraction_surjective n C hn))
    (g.comp ((toG C hC).comp (fractions n C).subtype))
    ((times n (TorCok (C * Cᵀ))).rangeRestrict_surjective.comp (fractionG_surjective n C hC hT)) ?_
  intro x
  rw [← Subtype.coe_inj, ← Subtype.coe_inj (a := g.comp ((toG C hC).comp (fractions n C).subtype) x)]
  exact kernelDot_zero_iff n C hC hT hn x

/-- An additive equivalence between residue-vector spaces already preserves
their dimensions. -/
theorem zmod_finrank_equiv {p : ℕ} {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Module (ZMod p) U] [Module (ZMod p) W] (e : U ≃+ W) :
    Module.finrank (ZMod p) U = Module.finrank (ZMod p) W :=
  (LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap p) e.bijective).finrank_eq

end
end TorsionRealization
