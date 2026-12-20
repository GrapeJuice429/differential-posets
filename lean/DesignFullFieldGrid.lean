import DesignFieldTemplate

/-!
# Row and column starters

Use a square grid of sites for each sheet. Row i follows (m i,v), while
column j follows (v,m j) and negates every field label. Two distinct
sites can share at most one of their two coordinates. Thus row and
column edges receive independent prescriptions, even when their starters
use a common site. The colors from the marked grid to the translation
sites run through all starter edges on all sheets.
-/

noncomputable section
namespace TorsionRealization.Design.Palette.Grid
open scoped Classical
variable {I V F : Type} {d : ℕ}

def turn (b : Bool) (p : I × I) : I × I := if b then p.swap else p

theorem turn_injective (b : Bool) : Function.Injective (turn (I := I) b) := by
  intro p q h
  cases b
  · exact h
  exact congrArg Prod.swap (show p.swap = q.swap from h)

def signed [Neg F] (b : Bool) (x : F) : F := if b then -x else x

theorem signed_injective [InvolutiveNeg F] (b : Bool) :
    Function.Injective (signed (F := F) b) := by
  cases b
  · exact fun _ _ h => h
  exact neg_injective

variable [LinearOrder V] (m : I ↪ V) (G : V → V → Prop)

/-- Sheet, row or column number, and direction. -/
abbrev Index (I : Type) := I × I × Bool
abbrev Shift := Bool × Edge G
abbrev Domain := (V × V) ⊕ Shift G
abbrev Color (I : Type) (G : V → V → Prop) := Index I × Edge G

def site (i : I) (b : Bool) : V ↪ Domain G where
  toFun v := .inl (turn b (m i,v))
  inj' := fun _ _ h => (Prod.mk.inj (turn_injective _ (Sum.inl.inj h))).2

variable [Nonempty I] [Nonempty (Edge G)]

def prescribed (s : I) : Domain G → Domain G → Color I G
  | .inl x,.inl y =>
      if x.1 = y.1 then
        Edge.hue (fun e => ((s,Function.invFun m x.1,false),e)) x.2 y.2
      else if x.2 = y.2 then
        Edge.hue (fun e => ((s,Function.invFun m x.2,true),e)) x.1 y.1
      else Classical.arbitrary _
  | .inl x,.inr t => ((Function.invFun m x.1,Function.invFun m x.2,t.1),t.2)
  | .inr t,.inl x => ((Function.invFun m x.1,Function.invFun m x.2,t.1),t.2)
  | .inr _,.inr _ => Classical.arbitrary _

theorem symmetric (s : I) (x y : Domain G) : prescribed m G s x y = prescribed m G s y x := by
  cases x with
  | inr => cases y <;> rfl
  | inl x =>
    cases y with
    | inr => rfl
    | inl y =>
      rw [prescribed,prescribed]
      by_cases h : x.1 = y.1
      · rw [if_pos h,if_pos h.symm,h,Edge.hue_symm]
      rw [if_neg h,if_neg (Ne.symm h)]
      by_cases k : x.2 = y.2
      · rw [if_pos k,if_pos k.symm,k,Edge.hue_symm]
      rw [if_neg k,if_neg (Ne.symm k)]

theorem prescribed_edge (s i : I) (b : Bool) (e : Edge G) :
    prescribed m G s (site m G i b e.val.1) (site m G i b e.val.2) = ((s,i,b),e) := by
  cases b
  · change prescribed m G s (.inl (m i,e.val.1)) (.inl (m i,e.val.2)) = _
    rw [prescribed,if_pos rfl,Function.leftInverse_invFun m.injective,Edge.hue_eq]
  change prescribed m G s (.inl (e.val.1,m i)) (.inl (e.val.2,m i)) = _
  rw [prescribed,if_neg e.property.1.ne,if_pos rfl,Function.leftInverse_invFun m.injective,
    Edge.hue_eq]

variable [Fintype I] [Fintype V] [Field F] [Fintype F] (P : Palette F (Color I G))

def label (f : I → Domain G ↪ F) (z : Index I) : V ↪ F where
  toFun v := signed z.2.2 (f z.1 (site m G z.2.1 z.2.2 v))
  inj' := fun _ _ h => (site m G _ _).injective
    ((f _).injective (signed_injective _ h))

/-- Prescribe one color per starter edge and one per marked cell and
translation site. The latter prescriptions are needed on just one sheet. -/
theorem starter (s : I) (hG : Has d G) (hq : bound (Domain G) (Color I G) < Fintype.card F) :
    ∃ (D : Starter P Unit (Index I) G) (x : I × I → F) (y : Shift G → F),
      (∀ b i j, D.label (s,i,b) (m j) = signed b (x (turn b (i,j)))) ∧
      ∀ p t, P.color (x p - y t) = ((p.1,p.2,t.1),t.2) ∧ x p ≠ y t := by
  choose f hf using fun r => P.embed (prescribed m G r) (symmetric m G r) hq
  let t (z : Index I) (e : Edge G) := (z,e)
  let a (_ : Index I) (_ : V) := ()
  have he (z : Index I) (e : Edge G) :
      P.color (label m G f z e.val.1 - label m G f z e.val.2) = t z e := by
    obtain ⟨r,i,b⟩ := z
    have hn := (site m G i b).injective.ne e.property.1.ne
    have hc := (hf r _ _ hn).trans (prescribed_edge m G r i b e)
    cases b
    · exact hc
    change P.color (-(f r (site m G i true e.val.1)) - -(f r (site m G i true e.val.2))) = _
    rw [neg_sub_neg,P.color_swap]
    exact hc
  have hk : Function.Bijective (keys a t) := by
    constructor
    · exact fun _ _ h => congrArg Prod.fst h
    rintro ⟨⟨z,e⟩,r⟩
    exact ⟨(z,e),Prod.ext rfl (Subsingleton.elim _ _)⟩
  obtain ⟨_,_,hb⟩ := hG
  let D := starterOfKeys P (label m G f) a t (fun u v h => ((hb u v).mpr h).1)
    (fun u v h => (hb v u).mp ((hb u v).mpr h).symm) (fun _ _ => Subsingleton.elim _ _) he hk
  let x (p : I × I) := f s (.inl (m p.1,m p.2))
  let y (t : Shift G) := f s (.inr t)
  refine ⟨D,x,y,?_,?_⟩
  · intro b i j
    cases b <;> rfl
  intro p u
  have hn : (Sum.inl (m p.1,m p.2) : Domain G) ≠ .inr u := Sum.inl_ne_inr
  refine ⟨(hf s _ _ hn).trans ?_,fun e => hn ((f s).injective e)⟩
  rw [prescribed,Function.leftInverse_invFun m.injective,Function.leftInverse_invFun m.injective]

end TorsionRealization.Design.Palette.Grid
