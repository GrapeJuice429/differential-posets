import DesignFieldDevelop
import DesignFieldEmbed

/-! # Symmetric edge prescriptions and the starter criterion -/

noncomputable section
namespace TorsionRealization.Design.Palette
open Finset
open scoped Classical
variable {V C F B S : Type} [LinearOrder V] {R : V → V → Prop}

/-- Choose one orientation per edge. -/
abbrev Edge (R : V → V → Prop) := {p : V × V // p.1 < p.2 ∧ R p.1 p.2}

namespace Edge

def hue [Nonempty C] (f : Edge R → C) (u v : V) : C :=
  if h : u < v ∧ R u v then f ⟨(u,v),h⟩ else
  if h : v < u ∧ R v u then f ⟨(v,u),h⟩ else Classical.arbitrary C

theorem hue_eq [Nonempty C] (f : Edge R → C) (e : Edge R) :
    hue f e.val.1 e.val.2 = f e := by
  rw [hue,dif_pos e.property]

theorem hue_symm [Nonempty C] (f : Edge R → C) (u v : V) :
    hue f u v = hue f v u := by
  unfold hue
  by_cases h : u < v ∧ R u v
  · rw [dif_pos h,dif_neg (fun ha => h.1.not_ge ha.1.le),dif_pos h]
  rw [dif_neg h]
  by_cases k : v < u ∧ R v u
  · rw [dif_pos k,dif_pos k]
  rw [dif_neg k,dif_neg k,dif_neg h]

def represents (e : Edge R) (u v : V) :=
  (u = e.val.1 ∧ v = e.val.2) ∨ (u = e.val.2 ∧ v = e.val.1)

theorem orient (hsep : ∀ x y, R x y → x ≠ y) (hsym : ∀ x y, R x y → R y x)
    {u v : V} (h : R u v) : ∃ e : Edge R, represents e u v := by
  rcases lt_or_gt_of_ne (hsep _ _ h) with hl|hl
  · exact ⟨⟨(u,v),hl,h⟩,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨⟨(v,u),hl,hsym _ _ h⟩,Or.inr ⟨rfl,rfl⟩⟩

theorem endpoints {e : Edge R} {u v w z : V} (h : represents e u v) (k : represents e w z) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end Edge

variable [Field F] [Fintype F] [Fintype C] [AddCommGroup B]
    (P : Palette F C) (f : S → V ↪ F) (a : S → V → B) (t : S → Edge R → C)

def keys (a : S → V → B) (t : S → Edge R → C) (z : S × Edge R) : C × B :=
  (t z.1 z.2,a z.1 z.2.val.1 - a z.1 z.2.val.2)

def starterOfKeys (hsep : ∀ x y, R x y → x ≠ y) (hsym : ∀ x y, R x y → R y x)
    (hflip : ∀ x y : B, x-y = y-x)
    (he : ∀ s (e : Edge R), P.color (f s e.val.1 - f s e.val.2) = t s e)
    (hk : Function.Bijective (keys a t)) : Starter P B S R where
  label := f
  aux := a
  sep := hsep
  symm := hsym
  flip := hflip
  cover := by
    intro c r
    obtain ⟨⟨s,e⟩,hs⟩ := hk.2 (c,r)
    exact ⟨s,_,_,e.property.2,(he s e).trans (congrArg Prod.fst hs),congrArg Prod.snd hs⟩
  unique := by
    have eval (s) (e : Edge R) (u v) (h : Edge.represents e u v) :
        keys a t (s,e) = (P.color (f s u - f s v), a s u - a s v) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Prod.ext (he _ _).symm rfl
      · exact Prod.ext ((he _ _).symm.trans (P.color_swap _ _)) (hflip _ _)
    intro s q u v w z huv hwz hcolor haux
    obtain ⟨e,he⟩ := Edge.orient hsep hsym huv
    obtain ⟨g,hg⟩ := Edge.orient hsep hsym hwz
    have h := hk.1 (show keys a t (s,e) = keys a t (q,g) from
      (eval s e u v he).trans ((Prod.ext hcolor haux).trans (eval q g w z hg).symm))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨rfl,Edge.endpoints he hg⟩

/-- The prescribed colors can be realized independently for each starter. -/
theorem realize_edges [Nonempty C] [Fintype V] (hq : bound V C < Fintype.card F) :
    ∃ f : S → V ↪ F, ∀ s (e : Edge R), P.color (f s e.val.1 - f s e.val.2) = t s e := by
  choose f hf using fun s => P.embed (Edge.hue (t s)) (Edge.hue_symm _) hq
  exact ⟨f,fun s e => (hf s _ _ e.property.1.ne).trans (Edge.hue_eq _ e)⟩

end TorsionRealization.Design.Palette
