import DesignEdges

/-!
# Replacing an edge by a clique with that edge missing

For d=s+2, the new vertices are indexed by an edge and an element of
Fin s. Expansion is functorial even when the vertex map collapses
the two old endpoints. No new edge is a loop.
-/
namespace TorsionRealization.Design
open Finset
open scoped Classical
noncomputable section
variable {V W E : Type} {s : ℕ}

abbrev More (V E : Type) (s : ℕ) := V ⊕ (E × Fin s)
abbrev Piece (s : ℕ) := (Bool × Fin s) ⊕ Pair (Fin s)
abbrev Next (E : Type) (s : ℕ) := E × Piece s

namespace Ports
variable (u : Ports E V)

def expand (s : ℕ) : Ports (Next E s) (More V E s)
  | (e, .inl (i,_)), false => .inl (u e i)
  | (e, .inl (_,a)), true => .inr (e,a)
  | (e, .inr p), b => .inr (e,Pair.ends (Fin s) p b)

lemma expanded_inj (k : Next E s) : Function.Injective (u.expand s k) := by
  rcases k with ⟨e,⟨i,a⟩|p⟩
  · intro x y
    cases x <;> cases y <;> simp [expand]
  exact fun x y h => (Pair.simple _).inj p (congrArg Prod.snd (Sum.inr.inj h))

@[simp] lemma old_first (e : E) (i : Bool) (a : Fin s) (x : V) :
    (u.expand s).atEdge (e,.inl (i,a)) (.inl x) ↔ u e i = x := by simp [either,expand]

@[simp] lemma new_first (e f : E) (i : Bool) (a b : Fin s) :
    (u.expand s).atEdge (e,.inl (i,a)) (.inr (f,b)) ↔ e=f ∧ a=b := by
  simp [either,expand]

@[simp] lemma old_second (e : E) (p : Pair (Fin s)) (x : V) :
    ¬ (u.expand s).atEdge (e,.inr p) (.inl x) := by simp [either,expand]

@[simp] lemma new_second (e f : E) (p : Pair (Fin s)) (b : Fin s) :
    (u.expand s).atEdge (e,.inr p) (.inr (f,b)) ↔
    e=f ∧ (Pair.ends _).atEdge p b := by
  simp only [atEdge,expand,Sum.inr.injEq,Prod.mk.injEq,exists_and_left]

lemma left_touch {x : V} {k : Next E s} (h : (u.expand s).atEdge k (.inl x)) :
    ∃ e i a, k = (e,.inl (i,a)) ∧ u e i = x := by
  rcases k with ⟨e,⟨i,a⟩|p⟩
  · exact ⟨e,i,a,rfl,(u.old_first _ _ _ _).mp h⟩
  exact (u.old_second e p x h).elim

lemma both_new {k : Next E s} {e f : E} {a b : Fin s}
    (ne : Sum.inr (α := V) (e,a) ≠ Sum.inr (f,b))
    (h : (u.expand s).atEdge k (.inr (e,a))) (l : (u.expand s).atEdge k (.inr (f,b))) :
    e=f ∧ a≠b ∧ ∃ p, k = (e,.inr p) ∧
      (Pair.ends _).atEdge p a ∧ (Pair.ends _).atEdge p b := by
  rcases k with ⟨g,⟨i,c⟩|p⟩
  · obtain ⟨rfl,rfl⟩ := (u.new_first _ _ _ _ _).mp h
    obtain ⟨rfl,rfl⟩ := (u.new_first _ _ _ _ _).mp l
    contradiction
  obtain ⟨rfl,hp⟩ := (u.new_second _ _ _ _).mp h
  obtain ⟨rfl,hq⟩ := (u.new_second _ _ _ _).mp l
  exact ⟨rfl,fun he => ne (by rw [he]),p,rfl,hp,hq⟩

lemma simple_expand (hu : ∀ e, Function.Injective (u e)) (s : ℕ) : (u.expand s).Simple := by
  have mix {k l : Next E s} {x : V} {f : E} {b : Fin s}
      (h : (u.expand s).atEdge k (.inl x)) (i : (u.expand s).atEdge k (.inr (f,b)))
      (h' : (u.expand s).atEdge l (.inl x)) (i' : (u.expand s).atEdge l (.inr (f,b))) : k=l := by
    obtain ⟨e,a,c,rfl,rfl⟩ := u.left_touch h
    obtain ⟨g,d,j,rfl,he⟩ := u.left_touch h'
    obtain ⟨rfl,rfl⟩ := (u.new_first _ _ _ _ _).mp i
    obtain ⟨rfl,rfl⟩ := (u.new_first _ _ _ _ _).mp i'
    rw [hu _ he]
  refine ⟨u.expanded_inj,?_⟩
  rintro k l (x|⟨e,a⟩) (y|⟨f,b⟩) n h i h' i'
  · obtain ⟨_,_,_,rfl,rfl⟩ := u.left_touch h
    exact (n (congrArg Sum.inl ((u.old_first _ _ _ _).mp i))).elim
  · exact mix h i h' i'
  · exact mix i h i' h'
  obtain ⟨_,ne,p,rfl,pa,pb⟩ := u.both_new n h i
  obtain ⟨_,_,q,rfl,qa,qb⟩ := u.both_new n h' i'
  rw [(Pair.simple _).unique ne pa pb qa qb]

lemma old_old (x y : V) : ¬(u.expand s).rel (.inl x) (.inl y) := by
  rintro ⟨n,k,h,i⟩
  obtain ⟨_,_,_,rfl,rfl⟩ := u.left_touch h
  exact n (congrArg Sum.inl ((u.old_first _ _ _ _).mp i))

lemma old_new (x : V) (e : E) (a : Fin s) :
    (u.expand s).rel (.inl x) (.inr (e,a)) ↔ u.atEdge e x := by
  constructor
  · rintro ⟨_,k,h,i⟩
    obtain ⟨_,b,_,rfl,rfl⟩ := u.left_touch h
    obtain ⟨rfl,rfl⟩ := (u.new_first _ _ _ _ _).mp i
    exact u.ends _ b
  · rintro ⟨b,rfl⟩
    exact ⟨by simp, (e,.inl (b,a)),by simp⟩

lemma new_new (e f : E) (a b : Fin s) :
    (u.expand s).rel (.inr (e,a)) (.inr (f,b)) ↔ e=f ∧ a≠b := by
  refine ⟨fun ⟨n,_,h,i⟩ => (u.both_new n h i).imp_right And.left,?_⟩
  rintro ⟨rfl,ne⟩
  obtain ⟨p,h,k⟩ := Pair.cover ne
  exact ⟨by simp [ne],(e,.inr p),(u.new_second _ _ _ _).mpr ⟨rfl,h⟩,
    (u.new_second _ _ _ _).mpr ⟨rfl,k⟩⟩

lemma expand_map (f : V → W) (s : ℕ) (k : Next E s) (i : Bool) :
    expand (fun e b => f (u e b)) s k i = Sum.map f id (u.expand s k i) := by
  rcases k with ⟨e,⟨b,a⟩|p⟩ <;> cases i <;> rfl

end Ports
end
end TorsionRealization.Design
