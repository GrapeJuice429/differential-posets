import BlocksPartition

/-! # Moving a pair partition to a star -/

namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {S : Finset V} {F : Finset (Finset V)}

def rename (e : V → W) (F : Finset (Finset V)) : Finset (Finset W) :=
  F.image (fun b => b.image e)

namespace PairPartition
variable (h : PairPartition S F) {e : V → W} (inj : Set.InjOn e ↑S)
include h inj

lemma mem_renamed {b} (hb : b ∈ F) {v} (hv : v ∈ S) :
    e v ∈ b.image e ↔ v ∈ b := by
  refine ⟨fun k => ?_, mem_image_of_mem _⟩
  obtain ⟨w, hw, hwv⟩ := mem_image.mp k
  exact inj (h.inside b hb hw) hv hwv ▸ hw

lemma map : PairPartition (S.image e) (rename e F) := by
  apply build
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    exact (h.nonempty c hc).image e
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    exact Finset.image_mono (f := e) (h.inside c hc)
  · intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨b,hb,hx',hy'⟩ := h.cover hx hy (ne ∘ congrArg e)
    exact ⟨_,mem_image_of_mem (fun b : Finset V => b.image e) hb,
      mem_image_of_mem _ hx', mem_image_of_mem _ hy'⟩
  · intro i j ne b c hb hc bix bjx cix cjx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp bix
    obtain ⟨y,hy,rfl⟩ := mem_image.mp bjx
    have xw := (h.mem_renamed inj hw (h.inside u hu hx)).mp cix
    have yw := (h.mem_renamed inj hw (h.inside u hu hy)).mp cjx
    rw [h.unique (ne ∘ congrArg e) hu hw hx hy xw yw]

lemma reps_map {v} (hv : v ∈ S) : reps (rename e F) (e v) = reps F v := by
  rw [reps_eq_card, reps_eq_card]
  symm
  refine card_bij (fun b _ => b.image e) ?_ ?_ ?_
  · intro b hb
    obtain ⟨bf,bv⟩ := mem_pencil.mp hb
    exact mem_pencil.mpr ⟨mem_image_of_mem (fun a : Finset V => a.image e) bf,mem_image_of_mem _ bv⟩
  · intro b hb c hc he
    change b.image e = c.image e at he
    have bf := (mem_pencil.mp hb).1
    have cf := (mem_pencil.mp hc).1
    ext x
    by_cases k : x ∈ S
    · rw [← h.mem_renamed inj bf k, ← h.mem_renamed inj cf k, he]
    · exact iff_of_false (fun z => k (h.inside b bf z)) (fun z => k (h.inside c cf z))
  · intro b hb
    obtain ⟨br,bv⟩ := mem_pencil.mp hb
    obtain ⟨u, hu, rfl⟩ := mem_image.mp br
    exact ⟨u,mem_pencil.mpr ⟨hu,(h.mem_renamed inj hu hv).mp bv⟩,rfl⟩

lemma sum_rename {G : Type*} [AddCommMonoid G] (f : W → G) :
    (∀ b ∈ rename e F, (∑ w ∈ b, f w) = 0) ↔
    (∀ b ∈ F, (∑ v ∈ b, f (e v)) = 0) := by
  have eq (b) (hb : b ∈ F) : (∑ w ∈ b.image e, f w) = ∑ v ∈ b, f (e v) :=
    sum_image (inj.mono (by exact h.inside b hb))
  constructor
  · intro g b hb
    rw [← eq b hb]
    exact g _ (mem_image_of_mem (fun a : Finset V => a.image e) hb)
  · intro g b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    exact (eq u hu).trans (g _ hu)

end PairPartition
end
end TorsionRealization
