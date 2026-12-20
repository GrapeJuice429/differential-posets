import DesignRails

/-!
# A finite clique transformer

This is the graph case of the transformer method of Barber, Kühn, Lo
and Osthus. For an edge-bijective homomorphism between disjoint simple
graphs, the same finite set of auxiliary pairs works on both sides.
No density or asymptotic assertion is used here.
-/
namespace TorsionRealization.Design
open scoped Classical
noncomputable section

variable {V E I : Type} {s : ℕ}

def Apart (P Q : V → Prop) : Prop := ∀ x, P x → Q x → False

lemma Apart.symm {P Q : V → Prop} (h : Apart P Q) : Apart Q P := fun x a b => h x b a

def Touch (P Q : V → Prop) (x y : V) := P x ∧ Q y ∨ P y ∧ Q x

namespace Ports
variable {u w : Ports E V} {z : E × Fin s ↪ V} {x y : V}

lemma rel_ends (h : u.rel x y) : u.Occupied x ∧ u.Occupied y := by
  obtain ⟨_,e,h,k⟩ := h
  exact ⟨⟨e,h⟩,⟨e,k⟩⟩

lemma ring_ends (h : Ring z x y) : x ∈ Set.range z ∧ y ∈ Set.range z := by
  obtain ⟨_,e,h,k⟩ := h
  exact ⟨h.range,k.range⟩

lemma rail_ends (h : u.Rail z x y) : u.Occupied x ∧ y ∈ Set.range z := by
  obtain ⟨e,hx,hy⟩ := h
  exact ⟨⟨e,hx⟩,hy.range⟩

lemma rails_touch (h : u.Rails z x y) : Touch u.Occupied (Set.range z) x y :=
  h.imp rail_ends rail_ends

lemma bands_ends {b : Bins u (s+1) I} (h : b.bands z x y) :
    x ∈ Set.range z ∧ y ∈ Set.range z := by
  obtain ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩⟩ := h
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

lemma collision (fu : u.Fresh z) (fw : w.Fresh z)
    (ap : Apart u.Occupied w.Occupied) {b : Bins w (s+1) I}
    (h : u.rel x y ∨ u.Rails z x y ∨ Ring z x y)
    (k : w.Rails z x y ∨ b.bands z x y) : False := by
  rcases h with h|h|h
  · obtain ⟨hx,hy⟩ := rel_ends h
    rcases k with (k|k)|k
    · exact ap x hx (rail_ends k).1
    · exact ap y hy (rail_ends k).1
    exact fu.not_on hx (bands_ends k).1
  · rcases rails_touch h with ⟨hx,hy⟩|⟨hy,hx⟩ <;> rcases k with (k|k)|k
    · exact ap x hx (rail_ends k).1
    · exact fw.not_on (rail_ends k).1 hy
    · exact fu.not_on hx (bands_ends k).1
    · exact fw.not_on (rail_ends k).1 hx
    · exact ap y hy (rail_ends k).1
    · exact fu.not_on hy (bands_ends k).2
  · rcases k with (k|k)|k
    · exact fw.not_on (rail_ends k).1 (ring_ends h).1
    · exact fw.not_on (rail_ends k).1 (ring_ends h).2
    · exact Bins.apart k h

/-- The same auxiliary relation T can be paired with either input. Every
edge of T touches the new vertices. The other endpoint is also controlled. -/
theorem transformer [Fintype E] [Fintype V] (hu : u.Simple) (hw : w.Simple)
    (fu : u.Fresh z) (fw : w.Fresh z) (ap : Apart u.Occupied w.Occupied)
    (div : u.Divisible (s+1)) (f : V → V) (hm : ∀ e j, w e j = f (u e j)) :
    ∃ T : V → V → Prop,
      Has (s+2) (fun x y => u.rel x y ∨ T x y) ∧
      Has (s+2) (fun x y => w.rel x y ∨ T x y) ∧
      ∀ x y, T x y → Touch (Set.range z)
        (fun v => v ∈ Set.range z ∨ u.Occupied v ∨ w.Occupied v) x y := by
  obtain ⟨I,_,⟨b⟩⟩ := Bins.exists_bins div
  let c := b.move f hw hm
  have same : c.bands z = b.bands z := rfl
  let T (x y : V) := u.Rails z x y ∨ w.Rails z x y ∨ Ring z x y ∨ b.bands z x y
  refine ⟨T,?_,?_,?_⟩
  · apply ((with_edges fu hu).join (c.complete fw hw)
      (fun _ _ h k => collision fu fw ap h k)).mono_eq
    intro x y
    rw [same]
    unfold T
    tauto
  · apply ((with_edges fw hw).join (b.complete fu hu)
      (fun _ _ h k => collision fw fu ap.symm h k)).mono_eq
    intro x y
    unfold T
    tauto
  · intro x y h
    rcases h with i|j|k|l
    · rcases rails_touch i with ⟨hx,hy⟩|⟨hy,hx⟩
      · exact .inr ⟨hy,.inr (.inl hx)⟩
      · exact .inl ⟨hx,.inr (.inl hy)⟩
    · rcases rails_touch j with ⟨hx,hy⟩|⟨hy,hx⟩
      · exact .inr ⟨hy,.inr (.inr hx)⟩
      · exact .inl ⟨hx,.inr (.inr hy)⟩
    · exact .inl ⟨(ring_ends k).1,.inl (ring_ends k).2⟩
    · exact .inl ⟨(bands_ends l).1,.inl (bands_ends l).2⟩

end Ports
end
end TorsionRealization.Design
