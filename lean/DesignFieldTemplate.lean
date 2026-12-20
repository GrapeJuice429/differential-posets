import DesignFieldEdges

/-!
# A starter with prescribed holes

Adding a disjoint clique ensures the template has an edge. An absorber
then supplies two decompositions of the template, before and after
deleting the marked relation. An extra vertex per edge controls the
locations of the holes after developing the starters.
-/

noncomputable section
namespace TorsionRealization.Design.Palette
open Finset
open scoped Classical
variable {I V J W : Type} {d : ℕ} {R : I → I → Prop}

theorem nonempty_template (hd : 3 ≤ d) (A : Absorber d R) :
    ∃ (V : Type) (_ : Fintype V) (m : I ↪ V) (G : V → V → Prop),
      (∃ x y, G x y) ∧ Has d G ∧ Has d (fun x y => G x y ∧ ¬ along m R x y) ∧
      ∀ x y, along m R x y → G x y := by
  let L : A.V ↪ A.V ⊕ Fin d := .inl
  let Q : Fin d ↪ A.V ⊕ Fin d := .inr
  let m := A.mark.trans L
  let G (x y : A.V ⊕ Fin d) :=
    along L (shadow A.before) x y ∨ along Q (fun a b => a ≠ b) x y
  have side (T : A.V → A.V → Prop) (U : Fin d → Fin d → Prop)
      (x y) (h : along L T x y) (k : along Q U x y) : False := by
    obtain ⟨a,b,rfl,rfl,_⟩ := h
    obtain ⟨u,v,h,_,_⟩ := k
    exact Sum.inr_ne_inl h
  have hcl : Has d (fun x y : Fin d => x ≠ y) :=
    (Has.single univ (by simp)).mono_eq (fun _ _ => by simp)
  have hB : Has d (shadow A.before) := ⟨_,A.packed,fun _ _ => Iff.rfl⟩
  have hA : Has d (shadow A.after) := ⟨_,A.replaced,fun _ _ => Iff.rfl⟩
  have hG (x y) (h : along m R x y) : along L (shadow A.before) x y := by
    obtain ⟨i,j,rfl,rfl,hij⟩ := h
    exact ⟨_,_,rfl,rfl,A.contains _ _ ⟨i,j,rfl,rfl,hij⟩⟩
  have hmark (a b) : along m R (L a) (L b) ↔ along A.mark R a b := by
    constructor
    · rintro ⟨i,j,hi,hj,h⟩
      exact ⟨i,j,L.injective hi,L.injective hj,h⟩
    rintro ⟨i,j,rfl,rfl,h⟩
    exact ⟨i,j,rfl,rfl,h⟩
  refine ⟨_,inferInstance,m,G,?_,(hB.embed L).join (hcl.embed Q) (side _ _),?_,
    fun _ _ h => Or.inl (hG _ _ h)⟩
  · let i : Fin d := ⟨0,by omega⟩
    let j : Fin d := ⟨1,by omega⟩
    exact ⟨Q i,Q j,Or.inr ⟨i,j,rfl,rfl,by simp [i,j]⟩⟩
  apply ((hA.embed L).join (hcl.embed Q) (side _ _)).mono_eq
  intro x y
  constructor
  · rintro (⟨a,b,rfl,rfl,h⟩|h)
    · obtain ⟨h,h'⟩ := (A.remove _ _).mp h
      exact ⟨Or.inl ⟨a,b,rfl,rfl,h⟩,fun hn => h' ((hmark _ _).mp hn)⟩
    exact ⟨Or.inr h,fun hn => side _ _ _ _ (hG _ _ hn) h⟩
  rintro ⟨⟨a,b,rfl,rfl,h⟩|h,hn⟩
  · exact Or.inl ⟨a,b,rfl,rfl,(A.remove _ _).mpr ⟨h,fun he => hn ((hmark a b).mpr he)⟩⟩
  exact Or.inr h

theorem holes_iff (A : J → V ↪ W) (m : I ↪ V) (e : J × I ↪ W)
    (he : ∀ j i, e (j,i) = A j (m i)) (x y : W) :
    (∃ j, along (A j) (along m R) x y) ↔ along e (copies J R) x y := by
  constructor
  · rintro ⟨j,u,v,rfl,rfl,i,k,rfl,rfl,h⟩
    exact ⟨(j,i),(j,k),he _ _,he _ _,rfl,h⟩
  rintro ⟨⟨j,i⟩,⟨l,k⟩,rfl,rfl,h,hR⟩
  change j = l at h
  subst l
  exact ⟨j,m i,m k,(he _ _).symm,(he _ _).symm,i,k,rfl,rfl,hR⟩

namespace Marked
variable [LinearOrder V] [Nonempty I] (m : I ↪ V) (G : V → V → Prop) [Nonempty (Edge G)]

abbrev Domain := V ⊕ Edge G

def prescribed (s : I) : Domain G → Domain G → I × Edge G
  | .inl x,.inl y => Edge.hue (fun e => (s,e)) x y
  | .inl x,.inr e => (Function.invFun m x,e)
  | .inr e,.inl x => (Function.invFun m x,e)
  | .inr _,.inr _ => Classical.arbitrary _

theorem symmetric (s : I) (x y : Domain G) : prescribed m G s x y = prescribed m G s y x := by
  cases x <;> cases y
  · exact Edge.hue_symm _ _ _
  all_goals rfl

variable {F : Type} [Fintype I] [Fintype V] [Field F] [Fintype F] (P : Palette F (I × Edge G))

theorem starter (hG : Has d G) (hq : bound (Domain G) (I × Edge G) < Fintype.card F) :
    ∃ (D : Starter P Unit I G) (y : I → Edge G → F),
      ∀ s i j, P.color (D.label s (m i) - y s j) = (i,j) ∧ D.label s (m i) ≠ y s j := by
  choose f hf using fun s => P.embed (prescribed m G s) (symmetric m G s) hq
  let x (s : I) : V ↪ F := Function.Embedding.inl.trans (f s)
  let y (s : I) (j : Edge G) := f s (.inr j)
  let t (s : I) (j : Edge G) := (s,j)
  let a (_ : I) (_ : V) := ()
  have he (s : I) (j : Edge G) : P.color (x s j.val.1 - x s j.val.2) = t s j := by
    have hn : (Sum.inl j.val.1 : Domain G) ≠ .inl j.val.2 :=
      fun e => j.property.1.ne (Sum.inl.inj e)
    exact (hf s _ _ hn).trans (Edge.hue_eq _ j)
  have hk : Function.Bijective (keys a t) := by
    constructor
    · intro z w h
      exact congrArg Prod.fst h
    rintro ⟨⟨s,j⟩,r⟩
    exact ⟨(s,j),Prod.ext rfl (Subsingleton.elim _ _)⟩
  obtain ⟨B,_,hb⟩ := hG
  let D := starterOfKeys P x a t (fun u v h => ((hb u v).mpr h).1)
    (fun u v h => (hb v u).mp ((hb u v).mpr h).symm) (fun _ _ => Subsingleton.elim _ _) he hk
  refine ⟨D,y,?_⟩
  intro s i j
  have hn : (Sum.inl (m i) : Domain G) ≠ .inr j := Sum.inl_ne_inr
  refine ⟨(hf s _ _ hn).trans ?_,fun e => hn ((f s).injective e)⟩
  rw [prescribed,Function.leftInverse_invFun m.injective]

end Marked
end TorsionRealization.Design.Palette
