import DesignBridge

/-! # A double expansion followed by a transformer -/
namespace TorsionRealization.Design
open Function
open scoped Classical
noncomputable section

variable {V W E : Type} {d s : ℕ}

/-- Combine the two expansion steps with the final transformer. -/
theorem Bridge.build {X Z Q : V → Prop} {R A U B T : V → V → Prop}
    (xz : Apart X Z) (xq : Apart X Q)
    (rx : ∀ x y, R x y → X x ∧ X y)
    (ax : ∀ x y, A x y → X x ∧ X y)
    (ux : ∀ x y, U x y → X x ∧ X y)
    (bq : ∀ x y, B x y → Q x ∧ Q y)
    (tz : ∀ x y, T x y → Touch Z (fun v => Z v ∨ X v ∨ Q v) x y)
    (ra : ∀ x y, R x y → A x y → False)
    (ru : ∀ x y, (R x y ∨ A x y) → U x y → False)
    (first : Has d (fun x y => R x y ∨ A x y))
    (second : Has d (fun x y => A x y ∨ U x y))
    (ht : Has d (fun x y => U x y ∨ T x y))
    (hb : Has d (fun x y => B x y ∨ T x y)) :
    Nonempty (Bridge d (fun v => X v ∨ Z v) Q R B) := by
  have no (x y) (h : X x ∧ X y) (k : T x y) : False :=
    (tz x y k).elim (fun l => xz _ h.1 l.1) (fun l => xz _ h.2 l.1)
  let M x y := A x y ∨ U x y ∨ T x y
  refine ⟨⟨M,?_,bq,?_,?_,?_,?_⟩⟩
  · intro x y h
    exact ⟨.inl (rx _ _ h).1,.inl (rx _ _ h).2⟩
  · intro x y h
    have f (v) (a : Z v ∨ X v ∨ Q v) : (X v ∨ Z v) ∨ Q v := by tauto
    rcases h with h|h|h
    · exact .inl ⟨.inl (ax _ _ h).1,.inl (.inl (ax _ _ h).2)⟩
    · exact .inl ⟨.inl (ux _ _ h).1,.inl (.inl (ux _ _ h).2)⟩
    rcases tz x y h with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨.inr a,f _ b⟩
    · exact .inr ⟨.inr a,f _ b⟩
  · intro x y h k
    exact k.elim (ra x y h) fun a => a.elim (ru _ _ (.inl h)) (no _ _ (rx x y h))
  · refine (first.join ht ?_).mono_eq (by intro x y; unfold M; tauto)
    intro x y h k
    exact k.elim (ru x y h) (no x y (h.elim (rx _ _) (ax _ _)))
  · refine (second.join hb ?_).mono_eq (by intro x y; unfold M; tauto)
    intro x y h k
    have p := h.elim (ax x y) (ux x y)
    exact k.elim (fun a => xq _ p.1 (bq _ _ a).1) (no x y p)

theorem along.ends {R : V → V → Prop} (e : V ↪ W) {x y : W}
    (h : along e R x y) : x ∈ Set.range e ∧ y ∈ Set.range e := by
  obtain ⟨a,b,rfl,rfl,_⟩ := h
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

lemma along.disjoint {R S : V → V → Prop}
    (h : ∀ x y, R x y → S x y → False) (e : V ↪ W) {x y}
    (i : along e R x y) (j : along e S x y) : False := by
  obtain ⟨a,b,rfl,rfl,u⟩ := i
  exact h a b u ((along.apply _ _ _ _).mp j)

namespace Ports
variable (u : Ports E V)

lemma embedded (e : V ↪ W) {x} (h : (u.embed e).Occupied x) : x ∈ Set.range e := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨_,rfl⟩

abbrev Extra (E : Type) (s : ℕ) := Next (Next E s) s × Fin s

theorem side [Fintype E] [Fintype V] [Fintype W] (hu : u.Simple) (div : u.Divisible (s+1))
    (p : Stage V E s ↪ W) (q : Stage Unit E s ↪ W) (z : Extra E s ↪ W)
    (pz : Apart (Set.range p) (Set.range z)) (pq : Apart (Set.range p) (Set.range q))
    (zq : Apart (Set.range z) (Set.range q)) :
    Nonempty (Bridge (s+2) (fun v => v ∈ Set.range p ∨ v ∈ Set.range z) (Set.range q)
      (along ((start V E s).trans p) u.rel) (along q (bouquet E s).rel)) := by
  let a := (u.double s).embed p
  let b := (bouquet E s).embed q
  have hp {x} (h : a.Occupied x) : x ∈ Set.range p := (u.double s).embedded _ h
  have hq {x} (h : b.Occupied x) : x ∈ Set.range q := (bouquet E s).embedded _ h
  have fa : a.Fresh z := by
    intro e i j h
    exact pz _ (hp ⟨e,i,rfl⟩) ⟨j,h.symm⟩
  have fb : b.Fresh z := by
    intro e i j h
    exact zq _ ⟨j,h.symm⟩ (hq ⟨e,i,rfl⟩)
  have ap : Apart a.Occupied b.Occupied := fun _ l r => pq _ (hp l) (hq r)
  let f : W → W := Function.extend p (q ∘ collapse V E s) id
  have app (e i) : b e i = f (a e i) := by
    change q (bouquet E s e i) = Function.extend p _ _ (p (u.double s e i))
    rw [p.injective.extend_apply,u.to_bouquet]
    rfl
  have sb : (bouquet E s).Simple := double_simple (fun _ _ => ()) s
  obtain ⟨T,hT,hB,supp⟩ := transformer ((u.double_simple s).embed p) (sb.embed q)
    fa fb ap ((u.double_divisible hu div).embed p) f app
  rw [embed_rel] at hT hB
  rw [← along.trans]
  refine Bridge.build (A := along p (u.first s).rel) pz pq
    (fun _ _ => along.ends p) (fun _ _ => along.ends p)
    (fun _ _ => along.ends p) (fun _ _ => along.ends q) ?_ ?_ ?_
    ((u.first_fill hu s).push p) ((u.second_fill hu s).push p) hT hB
  · intro x y h
    have enlarge (v) (k : v ∈ Set.range z ∨ a.Occupied v ∨ b.Occupied v) :
        v ∈ Set.range z ∨ v ∈ Set.range p ∨ v ∈ Set.range q :=
      k.imp_right (Or.imp hp hq)
    exact (supp x y h).imp (And.imp_right (enlarge y)) (And.imp_right (enlarge x))
  · intro x y
    apply along.disjoint _ p
    rintro _ _ ⟨v,w,rfl,rfl,_⟩
    exact u.original_first_disjoint v w
  · intro x y h k
    rcases h with h|h
    · exact along.disjoint (fun _ _ h => u.double_separate (.inl h)) p h k
    · exact along.disjoint (fun _ _ h => u.double_separate (.inr h)) p h k

end Ports
end
end TorsionRealization.Design
