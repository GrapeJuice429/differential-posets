import MarkedSimultaneous
import TorsionSquare

/-!
# The marked realization theorem and the square-order criterion

The equivalence below takes an arbitrary bilinear form and subgroup.
Neither perfection nor finiteness is assumed in the necessity direction.
All occurrences are stated for integer up matrices of actual orders.
-/
namespace TorsionRealization
open Function Matrix Differential
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G]

/-- Realize a single marked pairing, including its distinguished subgroup. -/
theorem marked_realization [Finite G] (Y : Marked G) :
    ∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ Y.H) ∧ Nonempty (Isometry (ordinaryMarked o) Y) := by
  obtain ⟨L,hL,h⟩ := simultaneous_marked (I := Unit) (A := fun _ => G) (fun _ => Y)
  obtain ⟨P,V,_,_,S,a,B,_,each⟩ := h L hL (dvd_refl _)
  obtain ⟨M,_,_,_,_,_,X,po,o,_,_,_,_,_,_,_,e,f⟩ := each ()
  exact ⟨L,B.sizes,X,po,o,e,f⟩

/-- The group carrying the canonical marked form of an order. -/
abbrev GramGroup {r : ℕ} {p : ℕ → ℕ} {X : Type*} [PartialOrder X] (o : Ordinary r p X) :=
  TorCok (upZ o 2 * (upZ o 2)ᵀ)

/-- Isomorphism of the actual Gram torsion group to a proposed group,
carrying both the bilinear form and the specified subgroup. -/
def RealizesTriple (b : G →+ G →+ QZ) (H : AddSubgroup G) : Prop :=
  ∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
    (f : GramGroup o ≃+ G),
    (∀ x y, b (f x) (f y) = (ordinaryMarked o).form x y) ∧
    (∀ x, f x ∈ H ↔ x ∈ (ordinaryMarked o).H)

/-- Exactly the perfect symmetric pairings on finite groups with a
specified self-annihilating subgroup occur. -/
theorem realization_iff (b : G →+ G →+ QZ) (H : AddSubgroup G) :
    RealizesTriple b H ↔ Finite G ∧ (∀ x y, b x y = b y x) ∧ Bijective b ∧
      (∀ x, x ∈ H ↔ ∀ y : H, b x y = 0) := by
  constructor
  · rintro ⟨r,p,X,po,o,f,hb,hh⟩
    haveI : Finite (GramGroup o) := torCok_finite _
    let T := (ordinaryMarked o).pull f.symm
    have he : T.form = b := by
      ext x y
      obtain ⟨x,rfl⟩ := f.surjective x
      obtain ⟨y,rfl⟩ := f.surjective y
      change (ordinaryMarked o).form (f.symm (f x)) (f.symm (f y)) = _
      rw [f.symm_apply_apply,f.symm_apply_apply,hb]
    have hs : T.H = H := by
      ext x
      obtain ⟨x,rfl⟩ := f.surjective x
      change f.symm (f x) ∈ (ordinaryMarked o).H ↔ _
      rw [f.symm_apply_apply,hh]
    rw [← he,← hs]
    exact ⟨Finite.of_injective _ f.symm.injective,T.symm,T.perfect,T.self_perp⟩
  · rintro ⟨fin,sym,perp,h⟩
    let T : Marked G := ⟨b,sym,perp,H,h⟩
    obtain ⟨r,p,X,po,o,_,⟨f⟩⟩ := marked_realization T
    exact ⟨r,p,X,po,o,f.toAddEquiv,f.pairing,f.marked⟩

/-- No restriction beyond finiteness for the torsion of U₂. -/
theorem up_torsion_iff (G : Type) [AddCommGroup G] :
    (∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ G)) ↔ Finite G := by
  constructor
  · rintro ⟨r,p,X,po,o,⟨f⟩⟩
    haveI := torCok_finite (upZ o 2)
    exact Finite.of_injective _ f.symm.injective
  · intro fin
    obtain ⟨e⟩ := dual_equiv G
    haveI := Finite.of_injective _ e.injective
    obtain ⟨r,p,X,po,o,⟨f⟩,_⟩ := marked_realization (hyperbolic G)
    exact ⟨r,p,X,po,o,⟨f.trans (hyperbolicMark G)⟩⟩

/-- The torsion of U₂ U₂ᵀ realizes exactly the finite abelian groups of
square order. -/
theorem gram_torsion_iff (G : Type) [AddCommGroup G] :
    (∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (GramGroup o ≃+ G)) ↔ Finite G ∧ IsSquare (Nat.card G) := by
  constructor
  · rintro ⟨r,p,X,po,o,⟨f⟩⟩
    haveI : Finite (GramGroup o) := torCok_finite _
    refine ⟨Finite.of_injective _ f.symm.injective,Nat.card (TorCok (upZ o 2)),?_⟩
    rw [← Nat.card_congr f.toEquiv]
    exact (gram_card _ (ordinary_prefix o).injective).trans (sq _)
  · rintro ⟨fin,sq⟩
    obtain ⟨T⟩ := square_order_suffices G sq
    obtain ⟨r,p,X,po,o,_,⟨f⟩⟩ := marked_realization T
    exact ⟨r,p,X,po,o,⟨f.toAddEquiv⟩⟩

end
end TorsionRealization
