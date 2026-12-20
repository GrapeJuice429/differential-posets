import TorsionElementary
import TorsionCoordinates
import Mathlib.Algebra.Field.ZMod
import BlocksRelations
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rational nullity, modular nullity, and torsion rank

The characters into a field are the solutions of the transposed kernel
equations. A free factor contributes the same dimension over the rationals
and the residue field. A finite factor contributes only in the latter case,
with dimension that of its quotient by multiples of the prime.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

/-- Dimension of the quotient by `p` times the group. -/
def pRank (p : ℕ) (A : Type*) [AddCommGroup A] : ℕ :=
  Module.finrank (ZMod p) (ModN A p)

namespace Ranks

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D] {n : ℕ}

/-- In a free-times-finite decomposition the finite factor is the torsion subgroup. -/
def torsionFactor [Finite D] (e : A ≃+ (Fin n → ℤ) × D) :
    AddCommGroup.torsion A ≃+ D := by
  let f := ((AddMonoidHom.snd _ _).comp e.toAddMonoidHom).comp (AddCommGroup.torsion A).subtype
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hfin : IsOfFinAddOrder (x : A) := x.2
    obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have hz : (e x).1 = 0 := by
      apply nsmul_right_injective hm.ne'
      change m • (e x).1 = m • (0 : Fin n → ℤ)
      have h : m • e x = 0 := by rw [← map_nsmul, hmx, map_zero]
      rw [smul_zero]
      exact congr_arg Prod.fst h
    apply Subtype.ext
    apply e.injective
    rw [AddSubgroup.coe_zero, map_zero]
    exact Prod.ext hz hx
  · intro d
    obtain ⟨x, hx⟩ := e.surjective (0, d)
    obtain ⟨m, hm, hmd⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite d)
    have hfin : x ∈ AddCommGroup.torsion A := by
      rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨m, hm, e.injective ?_⟩
      rw [map_nsmul, hx, map_zero]
      exact Prod.ext (show m • (0 : Fin n → ℤ) = 0 from smul_zero m) hmd
    exact ⟨⟨x, hfin⟩, congr_arg Prod.snd hx⟩

/-- Split off the torsion subgroup of any finitely generated abelian group. -/
theorem split [Module.Finite ℤ A] :
    ∃ n : ℕ, Nonempty (A ≃+ (Fin n → ℤ) × AddCommGroup.torsion A) := by
  letI : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n, I, _, p, hp, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  letI : ∀ i, NeZero (p i ^ k i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let E := e.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv.prodCongr
    (DirectSum.addEquivProd _))
  exact ⟨n, ⟨E.trans ((AddEquiv.refl _).prodCongr (torsionFactor E).symm)⟩⟩

variable (K : Type*) [Field K]

/-- A homomorphism on a product is determined by its restrictions. -/
def productChars (A D : Type*) [AddCommGroup A] [AddCommGroup D] :
    (A × D →+ K) ≃ₗ[K] (A →+ K) × (D →+ K) where
  toFun f := (f.comp (AddMonoidHom.inl _ _), f.comp (AddMonoidHom.inr _ _))
  invFun f := f.1.coprod f.2
  left_inv f := by
    ext x
    change f (x.1, 0) + f (0, x.2) = f x
    rw [← map_add]
    simp
  right_inv f := by
    apply Prod.ext
    · ext x
      change f.1 x + f.2 0 = f.1 x
      simp
    · ext x
      change f.1 0 + f.2 x = f.2 x
      simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def charTransport (e : A ≃+ D) : (A →+ K) ≃ₗ[K] (D →+ K) where
  __ := e.addMonoidHomCongrLeft
  map_smul' _ _ := rfl

def freeChars (n : ℕ) : ((Fin n → ℤ) →+ K) ≃ₗ[K] (Fin n → K) where
  toFun f i := f (Pi.single i 1)
  invFun x := linComb x
  left_inv _ := int_hom_ext fun i => linComb_single _ i
  right_inv x := funext fun i => linComb_single x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_dimension (e : A ≃+ (Fin n → ℤ) × D) [Module.Finite K (D →+ K)] :
    Module.finrank K (A →+ K) = n + Module.finrank K (D →+ K) := by
  let E := (charTransport K e).trans ((productChars K _ _).trans
    ((freeChars K n).prodCongr (LinearEquiv.refl K _)))
  rw [E.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]

/-- A rational character of a finite group vanishes. -/
theorem rational_chars_trivial (D : Type*) [AddCommGroup D] [Finite D] :
    Subsingleton (D →+ ℚ) := by
  have h (f : D →+ ℚ) (x : D) : f x = 0 := by
    obtain ⟨m, hm, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite x)
    apply nsmul_right_injective hm.ne'
    change m • f x = m • (0 : ℚ)
    rw [← map_nsmul, hx, map_zero, smul_zero]
  exact ⟨fun f g => AddMonoidHom.ext fun x => (h f x).trans (h g x).symm⟩

variable (p : ℕ) [Fact p.Prime]

/-- Characters to the residue field are precisely linear forms on the quotient. -/
def charsModN (D : Type*) [AddCommGroup D] :
    Module.Dual (ZMod p) (ModN D p) ≃ₗ[ZMod p] (D →+ ZMod p) where
  toFun f := (ModN.liftEquiv' f).1
  invFun f := ModN.liftEquiv'.symm ⟨f, by
    intro d
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  left_inv f := ModN.liftEquiv'.symm_apply_apply f
  right_inv f := congr_arg Subtype.val (ModN.liftEquiv'.apply_symm_apply _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pRank_chars (D : Type*) [AddCommGroup D] :
    Module.finrank (ZMod p) (D →+ ZMod p) = pRank p D := by
  rw [← (charsModN p D).finrank_eq, Subspace.dual_finrank_eq, pRank]

theorem characters_compare [Module.Finite ℤ A] [Finite (AddCommGroup.torsion A)] :
    Module.finrank (ZMod p) (A →+ ZMod p) =
      Module.finrank ℚ (A →+ ℚ) + pRank p (AddCommGroup.torsion A) := by
  obtain ⟨n, ⟨e⟩⟩ := split (A := A)
  let D := ↥(AddCommGroup.torsion A)
  letI : Subsingleton (D →+ ℚ) := rational_chars_trivial D
  letI : Finite (D →+ ZMod p) :=
    Finite.of_injective (fun f : D →+ ZMod p => (f : D → ZMod p)) DFunLike.coe_injective
  letI : Module.Finite (ZMod p) (D →+ ZMod p) := Module.Finite.of_finite
  rw [split_dimension (ZMod p) e, split_dimension ℚ e, Module.finrank_zero_of_subsingleton (R := ℚ),
    add_zero, pRank_chars]

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] (C : Matrix B V ℤ)

/-- Evaluating a character on the named generators gives a solution of
the matrix equations over the chosen field. -/
def kernelChars :
    (Cok Cᵀ →+ K) ≃ₗ[K] LinearMap.ker (C.map (Int.castRingHom K)).mulVecLin := by
  let f : (Cok Cᵀ →+ K) →ₗ[K] (V → K) := {
    toFun := fun χ v => χ (cls C v)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hm (x : V → K) :
      x ∈ LinearMap.ker (C.map (Int.castRingHom K)).mulVecLin ↔ Presentation.Rel C x := by
    rw [LinearMap.mem_ker, funext_iff]
    simp [Presentation.Rel, Matrix.mulVec, dotProduct, zsmul_eq_mul]
  have hf (χ : Cok Cᵀ →+ K) : f χ ∈ LinearMap.ker (C.map (Int.castRingHom K)).mulVecLin := by
    rw [hm]
    intro b
    change ∑ v, C b v • χ (cls C v) = 0
    simp_rw [← map_zsmul]
    rw [← map_sum, Presentation.canonical C b, map_zero]
  refine LinearEquiv.ofBijective (f.codRestrict _ hf) ⟨?_, ?_⟩
  · intro χ ψ h
    exact Presentation.ext C fun v => congr_fun (congr_arg Subtype.val h) v
  · rintro ⟨x, hx⟩
    exact ⟨Presentation.lift C ((hm x).1 hx), Subtype.ext (funext (Presentation.lift_cls C ((hm x).1 hx)))⟩

theorem nullity_compare :
    Module.finrank (ZMod p) (modKernel p C) =
      Module.finrank ℚ (LinearMap.ker (ratMat C).mulVecLin) + pRank p (TorCok Cᵀ) := by
  letI : Finite (AddCommGroup.torsion (Cok Cᵀ)) := torCok_finite _
  exact (kernelChars (ZMod p) C).finrank_eq.symm.trans
    ((characters_compare p (A := Cok Cᵀ)).trans
      (congr_arg (· + _) (kernelChars ℚ C).finrank_eq))

end Ranks

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Nullity of a symmetric integral matrix modulo a prime is its rational
nullity plus the rank of its cokernel torsion modulo that prime. -/
theorem symmetric_nullity (p : ℕ) [Fact p.Prime] (M : Matrix B B ℤ) (hM : M.IsSymm) :
    Module.finrank (ZMod p) (modKernel p M) =
      Module.finrank ℚ (LinearMap.ker (ratMat M).mulVecLin) + pRank p (TorCok M) := by
  have h := Ranks.nullity_compare p M
  rwa [show Mᵀ = M from hM] at h

end
end TorsionRealization
