import WiringCapacity

/-!
# Identifying the marked quotient

The presentation on the core first forces descent through the selected
quotient. Each apex is forced by the already determined values in any
one of its three stars. The reverse map follows from the local relations.
-/
namespace TorsionRealization.Wiring
open Finset Graph Round Special
open scoped Classical
open scoped Matrix
noncomputable section
variable {n y t r d : ℕ} {S A H : Type} [AddCommGroup A] [Fintype A] [Fintype S] [NeZero n]
  {Q : Requests A S} {b : Batches n t A} (D : Supply Q b y)
  {B : Shape Q n r} [AddCommGroup H] {π : A →+ H} (s : Switch π t)

/-- The hypotheses after a single star changes its label assignment. -/
structure Selection (d : ℕ) (L : Layout B.base) : Prop where
  core : ∀ p : Point n, Core.Local r (B.base.star (.inl p)) (D.ink (b.dye s p)) (L.family (.inl p))
  site : ∀ u : Site Q, Special.Local d r (B.base.star (.inr u)) D.tags (L.family (.inr u))
  zero : ∀ v, 0 < L.extra v ↔ D.label v = 0

namespace Selection
variable {D s} {L : Layout B.base} (h : Selection D s d L)
include h

lemma project (hd : ∀ a : A, d • π a = 0) : Presentation.Rel L.C (π ∘ D.label) := by
  apply (L.rel_iff _).mpr
  constructor
  · rintro (p|u)
    · exact ((h.core p).pp.valid_congr (g := π ∘ D.ink (b.dye s p))
        (f := π ∘ D.label) (fun v _ => D.projects s _ _)).mpr ((h.core p).valid.map π)
    · apply ((h.site u).pp.valid_congr (f := π ∘ D.label)
        (g := weight (π (Q.label (group Q u).1)) ∘ D.tags) ?_).mpr ((h.site u).valid _ (hd _))
      intro v hv
      rw [Function.comp_apply,D.agrees u hv,Function.comp_apply]
      cases D.tags v <;> simp [weight]
  · intro v hv
    simp [(h.zero v).mp hv]

lemma local_maps [DecidableEq (Vertex Q n)] :
    ∃ g : Point n → A →+ Cok L.Cᵀ, ∀ p v, v ∈ star (group Q) (.inl p) →
      cls L.C v = g p (D.ink (b.dye s p) v) := by
  refine Classical.axiomOfChoice (r := fun p (g : A →+ Cok L.Cᵀ) =>
      ∀ v ∈ star (group Q) (.inl p), cls L.C v = g (D.ink (b.dye s p) v)) ?_
  intro p
  refine (h.core p).universal (cls L.C) (fun _ hb => L.relation _ hb) ?_
  intro v _ hz
  exact L.killed _ ((h.zero v).mpr ((D.status s p v).mp hz))

lemma complete [DecidableEq (Vertex Q n)] (back : H →+ Cok L.Cᵀ)
    (core : ∀ p v, v ∈ star (group Q) (.inl p) → back (π (D.label v)) = cls L.C v)
    (v : Vertex Q n) : back (π (D.label v)) = cls L.C v := by
  have blank (w) (hw : D.label w = 0) : back (π (D.label w)) = cls L.C w := by
    rw [L.killed _ ((h.zero w).mpr hw),hw,map_zero,map_zero]
  have rest (w : Vertex Q n) (nw : D.tags w ≠ .apex) :
      back (π (D.label w)) = cls L.C w := by
    rcases w with (l|⟨p,u⟩|x|z)
    · refine cases_line l (C := fun j => back (π (D.label (.inl j))) = cls L.C (.inl j))
        (fun p _ => core p _ (by simp)) (fun p => core p _ (by simp))
    · exact core p _ (by simp)
    · exact blank _ (if_neg (fun h => nw (by simp [Supply.tags,h])))
    · exact blank _ rfl
  by_cases hv : D.tags v = .apex
  · obtain ⟨x,rfl,_⟩ := (D.apex_iff v).mp hv
    obtain ⟨u,rfl⟩ := onto_group Q x
    let a := Q.label (group Q u).1
    have eq (w : Vertex Q n) (hw : w ∈ star (group Q) (.inr u)) :
        back (π (D.label w)) = weight (back (π a)) (D.tags w) := by
      rw [D.agrees _ hw]
      cases D.tags w <;> simp [weight,a]
    have done := (h.site u).force (cls L.C) (back (π a)) (fun _ hw => L.relation _ hw)
      (fun w hw ne => (rest w ne).symm.trans (eq w hw))
    exact (eq _ (by simp)).trans (done _ (by simp)).symm
  exact rest _ hv

theorem identify [DecidableEq (Vertex Q n)] (hd : ∀ a : A, d • π a = 0)
    (hs : Supply.Quiet s) (onto : Function.Surjective π) :
    ∃ e : Cok L.Cᵀ ≃+ H, ∀ v, e (cls L.C v) = π (D.label v) := by
  obtain ⟨g,hg⟩ := h.local_maps
  obtain ⟨back,hb⟩ := D.descend s B.odd hs onto (cls L.C) g hg
  exact Presentation.identify _ (h.project hd) (onto.comp (D.surjective B.odd))
    back (h.complete back hb)

end Selection
end
end TorsionRealization.Wiring
