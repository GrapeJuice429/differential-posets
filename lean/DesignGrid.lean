import DesignAbsorption

/-! # The row and column holes needed at an exceptional point -/
namespace TorsionRealization.Design
open Finset
open scoped Classical
noncomputable section
variable {U V E : Type} {s : ℕ}

theorem Has.copies [Fintype E] {d : ℕ} {R : V → V → Prop} (h : Has d R) :
    Has d (Design.copies E R) := by
  let e (i : E) : V ↪ E × V := ⟨fun x => (i,x),fun _ _ k => congrArg Prod.snd k⟩
  refine (Has.collect (fun i => h.embed (e i)) ?_).mono_eq ?_
  · rintro i j _ _ ⟨x,y,rfl,rfl,_⟩ ⟨a,b,hk,_,_⟩
    exact congrArg Prod.fst hk.symm
  · rintro ⟨i,x⟩ ⟨j,y⟩
    constructor
    · rintro ⟨k,a,b,h₁,h₂,g⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
      exact ⟨rfl,g⟩
    rintro ⟨h,g⟩
    change i=j at h
    subst j
    exact ⟨i,x,y,rfl,rfl,g⟩

/-- Taking one copy per edge of a d-clique supplies the edge-count
divisibility needed in addition to the vertex conditions. -/
theorem replicated [Fintype V] [Fintype E] (u : Ports E V)
    (hu : u.Simple) (hd : u.Divisible (s+1)) :
    Nonempty (Absorber (s+2) (copies (Pair (Fin (s+2))) u.rel)) := by
  let D := Fin (s+2)
  let w := Pair.ends D
  have sw : w.Simple := Pair.simple D
  have dw : w.Divisible (s+1) := by
    intro x
    rw [Ports.degree_neighbors sw]
    have h : w.rel x = fun y => x ≠ y := funext fun _ => propext (Pair.complete _ _)
    rw [h,hits_off,Fintype.card_fin]
    exact dvd_refl _
  have hw : Has (s+2) w.rel :=
    (Has.single (univ : Finset D) (by simp [D])).mono_eq
      fun x y => by simp [w, Pair.complete]
  let v := w.copiesOf E
  let eq := Equiv.prodComm (Pair D) E
  have hv : Has (s+2) (v.reindex eq).rel := by
    rw [Ports.reindex_rel,show v.rel = copies E w.rel from w.copies_rel E]
    exact hw.copies
  have a := Ports.absorb (u.copies_simple hu (Pair D)) (u.copies_divisible hd _)
    (v.reindex_simple (w.copies_simple sw _) eq)
    (v.reindex_divisible (w.copies_simple sw _) (w.copies_divisible dw _) eq) hv
  rw [u.copies_rel] at a
  exact a

namespace Grid
variable [LinearOrder U] [LinearOrder V]

abbrev Edges (U V : Type) [LinearOrder U] [LinearOrder V] :=
  (U × Pair V) ⊕ (V × Pair U)

def ports (U V : Type) [LinearOrder U] [LinearOrder V] : Ports (Edges U V) (U × V)
  | .inl (x,p), b => (x,Pair.ends _ p b)
  | .inr (y,p), b => (Pair.ends _ p b,y)

lemma row (x u : U) (p : Pair V) (v : V) :
    (ports U V).atEdge (.inl (x,p)) (u,v) ↔ x=u ∧ (Pair.ends V).atEdge p v := by
  simp only [Ports.atEdge,ports,Prod.mk.injEq,exists_and_left]

lemma col (y v : V) (p : Pair U) (u : U) :
    (ports U V).atEdge (.inr (y,p)) (u,v) ↔ y=v ∧ (Pair.ends U).atEdge p u := by
  simp only [Ports.atEdge,ports,Prod.mk.injEq,exists_and_left,and_comm]

lemma simple : (ports U V).Simple := by
  constructor
  · rintro (⟨x,p⟩|⟨y,p⟩) i j h
    · exact (Pair.simple V).inj p (congrArg Prod.snd h)
    · exact (Pair.simple U).inj p (congrArg Prod.fst h)
  rintro (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) ⟨x,y⟩ ⟨u,v⟩ n h k l m <;>
    simp only [row,col] at h k l m
  · have ne : y ≠ v := fun he => n (Prod.ext (h.1.symm.trans k.1) he)
    exact congrArg Sum.inl (Prod.ext (h.1.trans l.1.symm)
      ((Pair.simple V).unique ne h.2 k.2 l.2 m.2))
  · exact (n (Prod.ext (h.1.symm.trans k.1) (l.1.symm.trans m.1))).elim
  · exact (n (Prod.ext (l.1.symm.trans m.1) (h.1.symm.trans k.1))).elim
  · have ne : x ≠ u := fun he => n (Prod.ext he (h.1.symm.trans k.1))
    exact congrArg Sum.inr (Prod.ext (h.1.trans l.1.symm)
      ((Pair.simple U).unique ne h.2 k.2 l.2 m.2))

def hole (x y : U × V) := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)

lemma rel : (ports U V).rel = hole := by
  funext ⟨x,y⟩ ⟨u,v⟩
  apply propext
  refine and_congr_right fun ne => ?_
  constructor
  · rintro ⟨⟨i,a⟩|⟨i,a⟩,h,k⟩
    · simp only [row] at h k
      exact .inl (h.1.symm.trans k.1)
    · simp only [col] at h k
      exact .inr (h.1.symm.trans k.1)
  · change x=u ∨ y=v → _
    rintro (rfl|rfl)
    · obtain ⟨a,h,k⟩ := Pair.cover (show y ≠ v from fun e => ne (Prod.ext rfl e))
      exact ⟨.inl (x,a),(row _ _ _ _).mpr ⟨rfl,h⟩,(row _ _ _ _).mpr ⟨rfl,k⟩⟩
    · obtain ⟨a,h,k⟩ := Pair.cover (show x ≠ u from fun e => ne (Prod.ext e rfl))
      exact ⟨.inr (y,a),(col _ _ _ _).mpr ⟨rfl,h⟩,(col _ _ _ _).mpr ⟨rfl,k⟩⟩

lemma degree [Fintype U] [Fintype V] (x : U) (y : V) :
    (ports U V).degree (x,y) = Fintype.card V - 1 + (Fintype.card U - 1) := by
  rw [Ports.degree_neighbors simple,rel,hits_prod]
  have c (u : U) : hits (fun v => hole (x,y) (u,v)) =
      (if x=u then Fintype.card V - 1 else 0) + if x≠u then 1 else 0 := by
    by_cases he : x=u
    · subst u
      simpa [hole] using hits_off y
    rw [if_neg he,if_pos he,zero_add]
    rw [hits.congr (q := fun v => y=v) (by intro v; simp [hole,Ne,he]),hits.eq_one]
    exact ⟨y,rfl,fun _ h => h.symm⟩
  simp_rw [c]
  rw [sum_add_distrib,Fintype.sum_ite_eq]
  congr 1
  refine Eq.trans ?_ (hits_off x)
  exact sum_congr rfl fun i _ => by by_cases h : x=i <;> simp [h]

end Grid

abbrev Cell (d : ℕ) := Fin (2*d) × Fin (d-1)
abbrev Patches (d : ℕ) := Pair (Fin d) × Cell d

def gridHoles (d : ℕ) : Patches d → Patches d → Prop :=
  copies (Pair (Fin d)) Grid.hole

theorem grid_absorber (d : ℕ) (hd : 3 ≤ d) : Nonempty (Absorber d (gridHoles d)) := by
  obtain ⟨s,rfl⟩ : ∃ s, d = s+2 := ⟨d-2,by omega⟩
  let u := Grid.ports (Fin (2*(s+2))) (Fin (s+2-1))
  have div : u.Divisible (s+1) := by
    rintro ⟨x,y⟩
    unfold u
    rw [Grid.degree,Fintype.card_fin,Fintype.card_fin]
    exact ⟨3,by omega⟩
  have h := replicated u Grid.simple div
  unfold u at h
  rwa [Grid.rel] at h

end
end TorsionRealization.Design
