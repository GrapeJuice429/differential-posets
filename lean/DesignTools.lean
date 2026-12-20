import DesignDefs
import BlocksRename

/-! # Basic operations on edge-disjoint clique packings -/
namespace TorsionRealization.Design
open Finset
open scoped Classical
noncomputable section
variable {V W I : Type} {F G : Finset (Finset V)} {d : ℕ}
  {R : V → V → Prop} {T : W → W → Prop}

lemma shadow.symm {x y} (h : shadow F x y) : shadow F y x := by
  obtain ⟨n,b,hb,hx,hy⟩ := h
  exact ⟨n.symm,b,hb,hy,hx⟩

lemma shadow.union (F G : Finset (Finset V)) (x y : V) :
    shadow (F ∪ G) x y ↔ shadow F x y ∨ shadow G x y := by
  simp only [shadow,mem_union]
  constructor
  · rintro ⟨n,b,h|h,hx,hy⟩
    · exact Or.inl ⟨n,b,h,hx,hy⟩
    · exact Or.inr ⟨n,b,h,hx,hy⟩
  · rintro (⟨n,b,h,hx,hy⟩|⟨n,b,h,hx,hy⟩)
    · exact ⟨n,b,Or.inl h,hx,hy⟩
    · exact ⟨n,b,Or.inr h,hx,hy⟩

lemma Pack.union (f : Pack d F) (g : Pack d G)
    (dis : ∀ x y, shadow F x y → shadow G x y → False) : Pack d (F ∪ G) := by
  constructor
  · intro b h
    exact (mem_union.mp h).elim (f.size b) (g.size b)
  intro x y n b c hb hc xb yb xc yc
  rcases mem_union.mp hb with h|h <;> rcases mem_union.mp hc with k|k
  · exact f.linear n h k xb yb xc yc
  · exact (dis x y ⟨n,b,h,xb,yb⟩ ⟨n,c,k,xc,yc⟩).elim
  · exact (dis x y ⟨n,c,k,xc,yc⟩ ⟨n,b,h,xb,yb⟩).elim
  · exact g.linear n h k xb yb xc yc

lemma Pack.embed (h : Pack d F) (e : V ↪ W) : Pack d (rename e F) := by
  constructor
  · intro b hb
    obtain ⟨b,h₁,rfl⟩ := mem_image.mp hb
    rw [card_image_of_injective _ e.injective, h.size b h₁]
  intro x y n b c hb hc xb yb xc yc
  obtain ⟨b,h₁,rfl⟩ := mem_image.mp hb
  obtain ⟨c,h₂,rfl⟩ := mem_image.mp hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp xb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp yb
  obtain ⟨i',hi',k⟩ := mem_image.mp xc
  obtain ⟨j',hj',l⟩ := mem_image.mp yc
  have he := h.linear (fun eq => n (congrArg e eq)) h₁ h₂ hi hj
    (e.injective k ▸ hi') (e.injective l ▸ hj')
  rw [he]

lemma shadow.embed (F : Finset (Finset V)) (e : V ↪ W) (x y : W) :
    shadow (rename e F) x y ↔ along e (shadow F) x y := by
  constructor
  · rintro ⟨n,b,hb,hx,hy⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨i,j,rfl,rfl,fun eq => n (congrArg e eq),u,hu,hi,hj⟩
  · rintro ⟨i,j,rfl,rfl,n,b,hb,hi,hj⟩
    exact ⟨fun eq => n (e.injective eq),_,mem_image_of_mem (fun s : Finset V => s.image e) hb,
      mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩

lemma along.apply (e : V ↪ W) (R : V → V → Prop) (i j : V) :
    along e R (e i) (e j) ↔ R i j := by
  refine ⟨?_,fun h => ⟨i,j,rfl,rfl,h⟩⟩
  rintro ⟨x,y,h,k,r⟩
  rwa [← e.injective h,← e.injective k]

theorem Has.embed (h : Has d R) (e : V ↪ W) : Has d (along e R) := by
  obtain ⟨F,p,s⟩ := h
  exact ⟨_,p.embed e,fun x y => by simp only [shadow.embed,along,s]⟩

theorem Has.transfer (h : Has d R) (e : V ≃ W)
    (he : ∀ x y, R x y ↔ T (e x) (e y)) : Has d T := by
  obtain ⟨F,p,s⟩ := h.embed e.toEmbedding
  refine ⟨F,p,?_⟩
  intro x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  exact (s _ _).trans ((along.apply _ _ _ _).trans (he i j))

theorem Has.mono_eq {R' : V → V → Prop} (h : Has d R) (he : ∀ x y, R x y ↔ R' x y) :
    Has d R' := h.transfer (Equiv.refl V) he

lemma Has.single (b : Finset V) (hb : b.card = d) :
    Has d (fun x y => x ≠ y ∧ x ∈ b ∧ y ∈ b) := by
  exact ⟨{b},⟨fun _ h => mem_singleton.mp h ▸ hb,fun _ _ _ _ _ h k _ _ _ _ =>
    (mem_singleton.mp h).trans (mem_singleton.mp k).symm⟩,by simp [shadow]⟩

theorem Has.join {R' : V → V → Prop} (h : Has d R) (h' : Has d R')
    (dis : ∀ x y, R x y → R' x y → False) :
    Has d (fun x y => R x y ∨ R' x y) := by
  obtain ⟨F,p,s⟩ := h
  obtain ⟨G,p',s'⟩ := h'
  exact ⟨_,p.union p' (fun x y i j => dis _ _ ((s x y).mp i) ((s' x y).mp j)),
    fun x y => by rw [shadow.union,s,s']⟩

theorem Has.collect [Fintype I] {U : I → V → V → Prop} (h : ∀ i, Has d (U i))
    (dis : ∀ i j x y, U i x y → U j x y → i = j) :
    Has d (fun x y => ∃ i, U i x y) := by
  choose F p s using h
  refine ⟨univ.biUnion F,⟨?_,?_⟩,?_⟩
  · intro b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    exact p i |>.size _ hi
  · intro x y n b c hb hc xb yb xc yc
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hc
    have he := dis i j x y ((s i x y).mp ⟨n,b,hi,xb,yb⟩) ((s j x y).mp ⟨n,c,hj,xc,yc⟩)
    subst j
    exact (p i).linear n hi hj xb yb xc yc
  · intro x y
    constructor
    · rintro ⟨n,b,hb,xb,yb⟩
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
      exact ⟨i,(s i x y).mp ⟨n,b,hi,xb,yb⟩⟩
    · rintro ⟨i,h⟩
      obtain ⟨n,b,hb,xb,yb⟩ := (s i x y).mpr h
      exact ⟨n,b,mem_biUnion.mpr ⟨i,mem_univ _,hb⟩,xb,yb⟩

end
end TorsionRealization.Design
