import WiringGroups
import SpecialLocal
import BlocksSelect

/-!
# A single switchable star for the marked construction

The star at infinity is fixed once for all quotients. No special star
changes, and every singleton row is retained.
-/
namespace TorsionRealization.Wiring
open Finset Graph Round Special
open scoped Classical Matrix
noncomputable section
variable {n y t r d u : ℕ} {S A : Type} [AddCommGroup A] [Fintype A] [Fintype S] [NeZero n]
  {Q : Requests A S} {b : Batches n t A} (D : Supply Q b y)
  {B : Shape Q n r} {F : Rows Q n}

theorem sheets (B : Shape Q n (2*d*u))
    (core : ∀ p : Point n, ∃ G, Core.Local (2*d*u) (B.base.star (.inl p)) D.label G)
    (hd : 8 ≤ d) (hu : 4 ≤ u) (hy : 3*y = (d-1)*u) (input : Design.SixInput d y) :
    ∃ F, Sheets D B d F := by
  have site (x : Site Q) : ∃ G, Special.Local d (2*d*u) (B.base.star (.inr x)) D.tags G :=
    construction hd hu hy input (B.base.size _) (D.special x)
  choose C hc using core
  choose R hr using site
  exact ⟨Sum.elim C R,hc,hr⟩

namespace Sheets
variable {D} (h : Sheets D B d F)

def common (h : Sheets D B d F) {H : Type} [AddCommGroup H]
    (τ : A →+ H) (surj : Function.Surjective τ) (hd : ∀ a : H, d • a = 0)
    (ha : 3 ≤ Fintype.card A) (ht : Fintype.card A + 1 ≤ t) : Common r H := by
  let L := h.layout
  let pin : Point n ⊕ Site Q := .inl none
  refine ⟨Point n ⊕ Site Q,Vertex Q n,B.base,pin,L,τ ∘ D.label,?_⟩
  intro K _ φ onto
  let π := φ.comp τ
  obtain ⟨s,hs⟩ := bounded_switch π ha ht
  obtain ⟨w⟩ := Move.matching (B.base.star pin) D.label (D.ink (b.dye s none))
    (fun v _ => D.status s _ v)
    (fun a e => (D.ordinary B.odd none a e).trans (D.changed s hs B.odd none a e).symm)
  let M := L.changeAt w (h.core none)
  have one : OneStar pin L M := L.one w (h.core none)
  refine ⟨M,one,?_⟩
  have sel : Selection D s d M := by
    constructor
    · intro p
      by_cases he : p = none
      · subst p
        change Core.Local _ _ _ (L.atOne w pin)
        rw [Layout.atOne,if_pos rfl]
        exact w.move (h.core none)
      rw [one.same _ (by simpa [pin] using he),Batches.dye,if_neg he]
      exact h.core p
    · intro x
      rw [one.same _ (by simp [pin])]
      exact h.site x
    · intro v
      rw [one.singleton]
      exact h.zero v
  apply sel.identify _ hs (onto.comp surj)
  intro a
  change d • φ (τ a) = 0
  rw [← map_nsmul,hd,map_zero]

end Sheets
end
end TorsionRealization.Wiring
