import DesignResidueSwitch

/-!
# Completing every boundary link

The parallel copies have one coordinate per boundary vertex, each
with d−1 values. For a missing link to b, use the lines in direction b.
Two distinct points determine at most one such direction.
-/
namespace TorsionRealization.Design.Residue
open Finset Function
open scoped Classical
noncomputable section
variable {B U : Type} {d : ℕ}
    {X : B → B → Prop} {P : B → U → Prop} {Y : U → U → Prop}

abbrev Cube (d : ℕ) (B : Type) := B → Fin (d-1)
def line (b : B) (s t : Cube d B) := ∀ a, a ≠ b → s a = t a

lemma line.chain {b : B} {s t u : Cube d B} (h : line b s t) (k : line b s u) :
    line b t u := fun a ha => (h a ha).symm.trans (k a ha)

lemma line.direction {a b : B} {s t : Cube d B} (h : line a s t) (k : line b s t) (n : s ≠ t) :
    a = b := by
  by_contra he
  exact n (funext fun x => if q : x = a then k x (q ▸ he) else h x q)

variable (d) (P : B → U → Prop)
def missing (b : B) (v : U) (s : Cube d B) : Prop := ¬P b v ∧ (s b).val = 0

abbrev AxisIndex := {e : B × U × Cube d B // missing d P e.1 e.2.1 e.2.2}

variable {d P}

def strip (b : B) (u : U) (s : Cube d B) : Finset (B ⊕ (Cube d B × U)) :=
  insert (.inl b) (univ.image fun c => .inr (update s b c,u))

lemma strip_card (hd : 3 ≤ d) (b : B) (u : U) (s : Cube d B) : (strip b u s).card = d := by
  have hi : Injective (fun c => (Sum.inr (update s b c,u) : B ⊕ (Cube d B × U))) := by
    intro i j e
    simpa using congrFun (Prod.mk.inj (Sum.inr.inj e)).1 b
  rw [strip,card_insert_of_notMem (by simp),card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  omega

lemma strip_left (b c : B) (u : U) (s : Cube d B) : .inl c ∈ strip b u s ↔ c = b := by
  simp [strip]

lemma strip_right (b : B) (u v : U) (s t : Cube d B) :
    .inr (t,v) ∈ strip b u s ↔ u = v ∧ line b s t := by
  simp only [strip,mem_insert,Sum.inr_ne_inl,mem_image,mem_univ,true_and,
    Sum.inr.injEq,Prod.mk.injEq,false_or]
  constructor
  · rintro ⟨c,rfl,rfl⟩
    exact ⟨rfl,fun a h => (update_of_ne h c s).symm⟩
  rintro ⟨rfl,h⟩
  refine ⟨t b,?_ ,rfl⟩
  funext a
  by_cases q : a=b
  · subst a; exact update_self _ _ _
  rw [update_of_ne q,h a q]

lemma missing.unique {b : B} {u : U} {s t v : Cube d B}
    (h : missing d P b u s) (k : missing d P b u t) (i : line b s v) (j : line b t v) : s=t := by
  funext a
  by_cases q : a=b
  · subst a
    exact Fin.ext (h.2.trans k.2.symm)
  exact (i a q).trans (j a q).symm

lemma through (hd : 3 ≤ d) {b : B} {u : U} (e : ¬P b u) (s : Cube d B) :
    ∃ t, missing d P b u t ∧ line b t s := by
  refine ⟨update s b ⟨0,by omega⟩,⟨e,by simp⟩,fun a h => update_of_ne h _ _⟩

def event (i : AxisIndex d P) (x y : B ⊕ (Cube d B × U)) :=
  x ≠ y ∧ x ∈ strip i.val.1 i.val.2.1 i.val.2.2 ∧ y ∈ strip i.val.1 i.val.2.1 i.val.2.2

lemma event_unique (i j : AxisIndex d P) (x y : B ⊕ (Cube d B × U))
    (h : event i x y) (k : event j x y) : i=j := by
  rcases i with ⟨⟨a,u,s⟩,hi⟩
  rcases j with ⟨⟨b,v,t⟩,hj⟩
  rcases x with c|⟨r,w⟩ <;> rcases y with e|⟨q,z⟩ <;>
    simp only [event,strip_left,strip_right] at h k
  · exact (h.1 (congrArg _ (h.2.1.trans h.2.2.symm))).elim
  · obtain ⟨rfl,rfl,_⟩ := h.2
    obtain ⟨rfl,rfl,_⟩ := k.2
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (missing.unique hi hj h.2.2.2 k.2.2.2)))
  · have e₁ := h.2.2.symm.trans k.2.2
    have e₂ := h.2.1.1.trans k.2.1.1.symm
    subst b v
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (missing.unique hi hj h.2.1.2 k.2.1.2)))
  · have ne : r ≠ q := fun e => h.1 (congrArg _ (Prod.ext e (h.2.1.1.symm.trans h.2.2.1)))
    have e₁ := (line.chain h.2.1.2 h.2.2.2).direction (line.chain k.2.1.2 k.2.2.2) ne
    have e₂ := h.2.1.1.trans k.2.1.1.symm
    subst b v
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (missing.unique hi hj h.2.1.2 k.2.1.2)))

def lines (P : B → U → Prop) (i j : Cube d B × U) : Prop :=
  i.2 = j.2 ∧ i.1 ≠ j.1 ∧ ∃ b, ¬P b i.2 ∧ line b i.1 j.1

lemma event_iff (hd : 3 ≤ d) (x y : B ⊕ (Cube d B × U)) :
    (∃ i : AxisIndex d P, event i x y) ↔
    blend empty (fun b (i : Cube d B × U) => ¬P b i.2) (lines P) x y := by
  rcases x with b|⟨r,w⟩ <;> rcases y with c|⟨q,z⟩ <;>
    simp only [event,blend,strip_left,strip_right,empty]
  · rw [iff_false]
    rintro ⟨_,n,h,k⟩
    exact n (congrArg _ (h.trans k.symm))
  · constructor
    · rintro ⟨⟨⟨a,u,s⟩,h⟩,_,rfl,rfl,_⟩
      exact h.1
    intro e
    obtain ⟨s,hs,hq⟩ := through hd e q
    exact ⟨⟨(b,z,s),hs⟩,by simp,rfl,rfl,hq⟩
  · constructor
    · rintro ⟨⟨⟨a,u,s⟩,h⟩,_,⟨rfl,_⟩,rfl⟩
      exact h.1
    intro e
    obtain ⟨s,hs,hr⟩ := through hd e r
    exact ⟨⟨(c,w,s),hs⟩,by simp,⟨rfl,hr⟩,rfl⟩
  · constructor
    · rintro ⟨⟨⟨a,u,s⟩,h⟩,n,⟨hu,hr⟩,hv,hq⟩
      have g := hu.symm.trans hv
      exact ⟨g,fun e => n (congrArg _ (Prod.ext e g)),a,hu ▸ h.1,line.chain hr hq⟩
    rintro ⟨h,n,a,e,hq⟩
    obtain ⟨s,hs,hr⟩ := through hd e r
    exact ⟨⟨(a,w,s),hs⟩,fun he => n (Prod.mk.inj (Sum.inr.inj he)).1,
      ⟨rfl,hr⟩,h,fun i hi => (hr i hi).trans (hq i hi)⟩

theorem fill_missing [Fintype B] [Fintype U] (hd : 3 ≤ d) :
    Has d (blend empty (fun b (i : Cube d B × U) => ¬P b i.2) (lines P)) :=
  (Has.collect (U := event) (fun _ => Has.single _ (strip_card hd _ _ _)) event_unique).mono_eq
    (event_iff hd)

end
end TorsionRealization.Design.Residue
