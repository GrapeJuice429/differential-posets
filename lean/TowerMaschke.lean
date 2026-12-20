import TowerRep

/-!
# Invariant complements and equivariant projections

Averaging over the group gives invariant complements by Maschke's theorem.
In particular a one-dimensional endomorphism space forces irreducibility.
-/

noncomputable section
namespace Critical

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : ComplexRep G V}

abbrev Subrepresentation (ρ : ComplexRep G V) := ↥ρ.invtSubmodule

namespace Subrepresentation

abbrev toSubmodule (P : Subrepresentation ρ) : Submodule ℂ V := P.val

theorem toSubmodule_injective : Function.Injective (toSubmodule (ρ := ρ)) :=
  Subtype.val_injective

theorem stable (P : Subrepresentation ρ) (g : G) : P.toSubmodule ≤ P.toSubmodule.comap (ρ g) :=
  (Module.End.mem_invtSubmodule _).mp ((ρ.mem_invtSubmodule.mp P.property) g)

def toRepresentation (P : Subrepresentation ρ) : ComplexRep G P.toSubmodule :=
  ρ.subrepresentation P.toSubmodule P.stable

theorem exists_isCompl [Fintype G] (P : Subrepresentation ρ) :
    ∃ Q : Subrepresentation ρ, IsCompl P Q := by
  obtain ⟨Q,hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl (ρ.mapSubmodule P)
  refine ⟨ρ.mapSubmodule.symm Q, ρ.mapSubmodule.isCompl_iff.mpr ?_⟩
  rwa [OrderIso.apply_symm_apply]

theorem compl_submodules {P Q : Subrepresentation ρ} (h : IsCompl P Q) :
    IsCompl P.toSubmodule Q.toSubmodule :=
  ⟨disjoint_iff.mpr (congrArg toSubmodule h.inf_eq_bot),
   codisjoint_iff.mpr (congrArg toSubmodule h.sup_eq_top)⟩

/-- The projection commutes with the representation, since both summands are invariant. -/
theorem invariant_projection {P Q : Subrepresentation ρ} (h : IsCompl P Q) :
    ∃ f : ρ.IntertwiningMap ρ, (∀ x ∈ P.toSubmodule, f x = x) ∧
      ∀ x, f x ∈ P.toSubmodule := by
  have hc := compl_submodules h
  let f := P.toSubmodule.subtype.comp (P.toSubmodule.linearProjOfIsCompl Q.toSubmodule hc)
  have hP (x : V) (hx : x ∈ P.toSubmodule) : f x = x :=
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hc ⟨x,hx⟩)
  have hQ (x : V) (hx : x ∈ Q.toSubmodule) : f x = 0 :=
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hc ⟨x,hx⟩)
  have hf (g : G) (x : V) : f (ρ g x) = ρ g (f x) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ P.toSubmodule ⊔ Q.toSubmodule by rw [hc.sup_eq_top]; trivial)
    rw [map_add, map_add, map_add, hP u hu, hQ v hv, hP _ (P.stable g hu), hQ _ (Q.stable g hv)]
    simp
  exact ⟨ComplexRep.IntertwiningMap.ofLinearMap f hf, hP,
    fun x => (P.toSubmodule.linearProjOfIsCompl Q.toSubmodule hc x).property⟩

end Subrepresentation

theorem Gaetz.simple_of_end_one [Fintype G] (ρ : ComplexRep G V) [Nontrivial V]
    (h : Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1) : ρ.IsIrreducible := by
  refine ⟨fun P => or_iff_not_imp_left.mpr fun hp => ?_⟩
  obtain ⟨Q,hQ⟩ := Subrepresentation.exists_isCompl P
  obtain ⟨f,hf,hm⟩ := Subrepresentation.invariant_projection hQ
  obtain ⟨x,hx,hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show P.val ≠ ⊥ from fun h' => hp (Subtype.ext h'))
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _
    (ComplexRep.IntertwiningMap.one_ne_zero ρ)).mp h f
  have hx' : c • x = x := (congrArg (fun L : ρ.IntertwiningMap ρ => L x) hc).trans (hf x hx)
  obtain rfl : c = 1 := smul_left_injective ℂ hx₀ (hx'.trans (one_smul ℂ x).symm)
  rw [one_smul] at hc
  subst f
  exact Subtype.ext (eq_top_iff.mpr fun x _ => hm x)

end Critical
