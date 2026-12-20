import TowerUyarDefs
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Submodule
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Complex representations in the unbundled style

The tower proofs work with ordinary matrix representations. This file builds
the required representation theory using mathlib 4.24's invariant submodules,
invariant linear maps and the trace of the averaging projection. It proves
Schur's lemma and its converse for finite groups in the form required here.
-/

noncomputable section

namespace Critical

abbrev ComplexRep (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] :=
  Representation ℂ G V

namespace ComplexRep

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

def character (ρ : ComplexRep G V) (g : G) : ℂ := LinearMap.trace ℂ V (ρ g)

/-- No proper nonzero invariant linear subspace. -/
abbrev IsIrreducible (ρ : ComplexRep G V) := IsSimpleOrder ρ.invtSubmodule

/-- Maps invariant for the action by conjugation, equivalently equivariant maps. -/
abbrev IntertwiningMap (ρ : ComplexRep G V) (σ : ComplexRep G W) :=
  ↥(Representation.linHom ρ σ).invariants

namespace IntertwiningMap

variable {ρ : ComplexRep G V} {σ : ComplexRep G W}

instance : FunLike (ρ.IntertwiningMap σ) V W :=
  ⟨fun L => L.val, fun _ _ h => Subtype.ext (LinearMap.ext (congrFun h))⟩

instance : LinearMapClass (ρ.IntertwiningMap σ) ℂ V W where
  map_add L := L.val.map_add
  map_smulₛₗ L := L.val.map_smul

abbrev toLinearMap (f : ρ.IntertwiningMap σ) : V →ₗ[ℂ] W := f.val

theorem ext {f g : ρ.IntertwiningMap σ} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Subtype.ext h

theorem isIntertwining (f : ρ.IntertwiningMap σ) (g : G) (x : V) :
    f (ρ g x) = σ g (f x) := by
  have h := LinearMap.congr_fun (f.property g) (ρ g x)
  change σ g (f (ρ g⁻¹ (ρ g x))) = f (ρ g x) at h
  rwa [Representation.inv_self_apply, eq_comm] at h

def ofLinearMap (f : V →ₗ[ℂ] W) (h : ∀ (g : G) x, f (ρ g x) = σ g (f x)) :
    ρ.IntertwiningMap σ :=
  ⟨f, fun g => by
    apply LinearMap.ext
    intro x
    change σ g (f (ρ g⁻¹ x)) = f x
    rw [← h, Representation.self_inv_apply]⟩

instance : One (ρ.IntertwiningMap ρ) := ⟨ofLinearMap 1 (by intros; rfl)⟩

theorem one_ne_zero [Nontrivial V] (ρ : ComplexRep G V) : (1 : ρ.IntertwiningMap ρ) ≠ 0 :=
  fun h => _root_.one_ne_zero (α := Module.End ℂ V) (congrArg toLinearMap h)

theorem bijective [ρ.IsIrreducible] [σ.IsIrreducible] (f : ρ.IntertwiningMap σ) (hf : f ≠ 0) :
    Function.Bijective f.toLinearMap := by
  have h₀ : f.toLinearMap ≠ 0 := fun h => hf (ext h)
  have kh : LinearMap.ker f.toLinearMap ∈ ρ.invtSubmodule :=
    (ρ.mem_invtSubmodule).mpr fun g => (Module.End.mem_invtSubmodule _).mpr fun x hx => by
      change f x = 0 at hx
      change f (ρ g x) = 0
      rw [isIntertwining, hx, map_zero]
  have rh : LinearMap.range f.toLinearMap ∈ σ.invtSubmodule :=
    (σ.mem_invtSubmodule).mpr fun g => (Module.End.mem_invtSubmodule _).mpr fun _ ⟨x, hx⟩ =>
      ⟨ρ g x, (f.isIntertwining g x).trans (congrArg (σ g) hx)⟩
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rcases IsSimpleOrder.eq_bot_or_eq_top (⟨_, kh⟩ : ρ.invtSubmodule) with h | h
    · exact congrArg Subtype.val h
    · exact (h₀ (LinearMap.ker_eq_top.mp (congrArg Subtype.val h))).elim
  · apply LinearMap.range_eq_top.mp
    rcases IsSimpleOrder.eq_bot_or_eq_top (⟨_, rh⟩ : σ.invtSubmodule) with h | h
    · exact (h₀ (LinearMap.range_eq_bot.mp (congrArg Subtype.val h))).elim
    · exact congrArg Subtype.val h

end IntertwiningMap

structure Equiv (ρ : ComplexRep G V) (σ : ComplexRep G W) where
  toLinearEquiv : V ≃ₗ[ℂ] W
  comm : ∀ g x, toLinearEquiv (ρ g x) = σ g (toLinearEquiv x)

variable {ρ : ComplexRep G V} {σ : ComplexRep G W}

instance : CoeFun (ρ.Equiv σ) (fun _ => V → W) := ⟨fun e => e.toLinearEquiv⟩

def Equiv.toIntertwiningMap (e : ρ.Equiv σ) : ρ.IntertwiningMap σ :=
  IntertwiningMap.ofLinearMap e.toLinearEquiv.toLinearMap e.comm

def Equiv.refl (ρ : ComplexRep G V) : ρ.Equiv ρ :=
  ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩

theorem char_iso (e : ρ.Equiv σ) : ρ.character = σ.character := by
  funext g
  have h : e.toLinearEquiv.conj (ρ g) = σ g := by
    apply LinearMap.ext
    intro y
    change e.toLinearEquiv (ρ g (e.toLinearEquiv.symm y)) = _
    rw [e.comm, e.toLinearEquiv.apply_symm_apply]
  unfold character
  rw [← h, LinearMap.trace_conj']

theorem char_conj (ρ : ComplexRep G V) (g h : G) :
    ρ.character (h * g * h⁻¹) = ρ.character g := by
  unfold character
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

theorem IsIrreducible.scalar [FiniteDimensional ℂ V] [ρ.IsIrreducible]
    (L : ρ.IntertwiningMap ρ) : ∃ c : ℂ, c • (1 : ρ.IntertwiningMap ρ) = L := by
  let _ : Nontrivial V := (Representation.invtSubmodule.nontrivial_iff ρ).mp inferInstance
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue L.toLinearMap
  obtain ⟨x,hx,hx₀⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  by_contra hn
  have hi := ((c • (1 : ρ.IntertwiningMap ρ) - L).bijective (sub_ne_zero.mpr hn)).injective
  apply hx₀
  apply hi
  rw [map_zero]
  exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hx).symm

theorem IsIrreducible.finrank_intertwiningMap_self [FiniteDimensional ℂ V]
    (ρ : ComplexRep G V) [ρ.IsIrreducible] :
    Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1 := by
  let _ : Nontrivial V := (Representation.invtSubmodule.nontrivial_iff ρ).mp inferInstance
  exact (finrank_eq_one_iff_of_nonzero' _ (IntertwiningMap.one_ne_zero ρ)).mpr scalar

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

@[simp] theorem char_one (ρ : ComplexRep G V) : ρ.character 1 = Module.finrank ℂ V := by
  simp [character]

theorem char_tensor (ρ : ComplexRep G V) (σ : ComplexRep G W) :
    character (ρ.tprod σ) = ρ.character * σ.character := by
  funext g
  exact LinearMap.trace_tensorProduct' _ _

theorem char_linHom (ρ : ComplexRep G V) (σ : ComplexRep G W) (g : G) :
    character (Representation.linHom ρ σ) g = ρ.character g⁻¹ * σ.character g :=
  FDRep.char_linHom (FDRep.of ρ) (FDRep.of σ) g

variable [Fintype G]

theorem card_inv_mul_sum_char_mul_char_eq_finrank (ρ : ComplexRep G V) (σ : ComplexRep G W) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, σ.character g * ρ.character g⁻¹ =
      (Module.finrank ℂ (ρ.IntertwiningMap σ) : ℂ) := by
  let _ : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  have h := FDRep.average_char_eq_finrank_invariants (FDRep.of (Representation.linHom ρ σ))
  rw [invOf_eq_inv, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card]
  refine Eq.trans ?_ h
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact (mul_comm _ _).trans (char_linHom ρ σ g).symm

open scoped Classical in
theorem char_orthonormal (ρ : ComplexRep G V) (σ : ComplexRep G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * σ.character g⁻¹ =
      if Nonempty (σ.Equiv ρ) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e⟩ := h
    rw [char_iso e, card_inv_mul_sum_char_mul_char_eq_finrank,
      IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  · have hz : Subsingleton (σ.IntertwiningMap ρ) := by
      have he (f : σ.IntertwiningMap ρ) : f = 0 := by
        by_contra hf
        exact h ⟨⟨LinearEquiv.ofBijective f.toLinearMap (f.bijective hf), f.isIntertwining⟩⟩
      exact ⟨fun f g => (he f).trans (he g).symm⟩
    rw [card_inv_mul_sum_char_mul_char_eq_finrank, Module.finrank_zero_iff.mpr hz, Nat.cast_zero]

end ComplexRep
end Critical
