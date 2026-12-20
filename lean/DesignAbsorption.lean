import DesignStep

/-!
# Finite removal of a clique-divisible graph

We compare two graphs with the same edge index type, the second already
decomposed into cliques. The auxiliary vertices live in finite disjoint
sums. The statement is independent of how large these sums become.
-/
namespace TorsionRealization.Design
open Function Finset
open scoped Classical
noncomputable section

variable {E V W I : Type} {s : ℕ}

namespace Ports
abbrev Bank (V E : Type) (s : ℕ) := Stage V E s ⊕ Extra E s
abbrev Arena (V W E : Type) (s : ℕ) := Bank V E s ⊕ Bank W E s ⊕ Stage Unit E s

theorem absorb [Fintype V] [Fintype W] [Fintype E] {u : Ports E V} {w : Ports E W}
    (hu : u.Simple) (du : u.Divisible (s+1)) (hw : w.Simple) (dw : w.Divisible (s+1))
    (h : Has (s+2) w.rel) : Nonempty (Absorber (s+2) u.rel) := by
  let X := Arena V W E s
  let p : Stage V E s ↪ X := Embedding.inl.trans Embedding.inl
  let z : Extra E s ↪ X := Embedding.inr.trans Embedding.inl
  let p' : Stage W E s ↪ X := Embedding.inl.trans (Embedding.inl.trans Embedding.inr)
  let z' : Extra E s ↪ X := Embedding.inr.trans (Embedding.inl.trans Embedding.inr)
  let q : Stage Unit E s ↪ X := Embedding.inr.trans Embedding.inr
  have sep {A B C : Type} {i : A ↪ C} {j : B ↪ C} (hij : ∀ a b, i a ≠ j b) :
      Apart (Set.range i) (Set.range j) := by
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    exact hij a b hb.symm
  have pq : Apart (Set.range p) (Set.range q) :=
    sep (by intro a b e; cases e)
  have zq : Apart (Set.range z) (Set.range q) :=
    sep (by intro a b e; cases e)
  have p'q : Apart (Set.range p') (Set.range q) :=
    sep (by intro a b e; cases e)
  have z'q : Apart (Set.range z') (Set.range q) :=
    sep (by intro a b e; cases e)
  obtain ⟨l⟩ := u.side hu du p q z (sep (by intro a b e; cases e)) pq zq
  obtain ⟨r⟩ := w.side hw dw p' q z' (sep (by intro a b e; cases e)) p'q z'q
  refine Bridge.absorb l r ?_ (fun x h => h.elim (pq x) (zq x))
    (fun x h => h.elim (p'q x) (z'q x)) (h.embed _)
  rintro _ (⟨_,rfl⟩|⟨_,rfl⟩) (⟨_,e⟩|⟨_,e⟩) <;> cases e

variable (u : Ports E V)
def copiesOf (I : Type) : Ports (I × E) (I × V) :=
  fun e b => (e.1,u e.2 b)

lemma copies_touch (i j : I) (e : E) (x : V) :
    (u.copiesOf I).atEdge (i,e) (j,x) ↔ i=j ∧ u.atEdge e x := by
  simp only [copiesOf,atEdge,Prod.mk.injEq,exists_and_left]

lemma copies_rel (I : Type) : (u.copiesOf I).rel = copies I u.rel := by
  funext x y
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  apply propext
  constructor
  · rintro ⟨n,⟨k,e⟩,h,l⟩
    obtain ⟨rfl,hx⟩ := (u.copies_touch _ _ _ _).mp h
    obtain ⟨rfl,hy⟩ := (u.copies_touch _ _ _ _).mp l
    exact ⟨rfl,fun he => n (Prod.ext rfl he),e,hx,hy⟩
  · rintro ⟨h,n,e,hx,hy⟩
    change i=j at h
    subst j
    exact ⟨fun he => n (congrArg Prod.snd he),(i,e),
      (u.copies_touch _ _ _ _).mpr ⟨rfl,hx⟩,(u.copies_touch _ _ _ _).mpr ⟨rfl,hy⟩⟩

lemma copies_simple (h : u.Simple) (I : Type) : (u.copiesOf I).Simple := by
  refine ⟨fun i _ _ e => h.inj _ (congrArg Prod.snd e),?_⟩
  rintro ⟨i,e⟩ ⟨j,f⟩ ⟨k,x⟩ ⟨l,y⟩ n hx hy kx ky
  rw [copies_touch] at hx hy kx ky
  have eq := hx.1.trans kx.1.symm
  have kl := hx.1.symm.trans hy.1
  exact Prod.ext eq (h.unique (fun he => n (Prod.ext kl he)) hx.2 hy.2 kx.2 ky.2)

lemma copies_divisible [Fintype E] {k : ℕ} (h : u.Divisible k) (I : Type) [Fintype I] :
    (u.copiesOf I).Divisible k := by
  rintro ⟨i,x⟩
  have eq : (u.copiesOf I).degree (i,x) = u.degree x := by
    rw [degree_eq,degree_eq,← hits.eq_card,← hits.eq_card,hits_prod]
    have step (j : I) : hits (fun e => (u.copiesOf I).atEdge (j,e) (i,x)) =
        if j=i then hits (fun e => u.atEdge e x) else 0 := by
      by_cases e : j=i <;> simp [e,hits,copies_touch]
    simp_rw [step]
    rw [Fintype.sum_ite_eq']
  rw [eq]
  exact h x

def reindex (e : I ≃ E) : Ports I V := fun i => u (e i)

lemma reindex_rel (e : I ≃ E) : (u.reindex e).rel = u.rel := by
  funext x y
  apply propext
  refine and_congr_right fun _ => ⟨fun ⟨a,h,k⟩ => ⟨e a,h,k⟩,?_⟩
  rintro ⟨i,h,k⟩
  obtain ⟨a,rfl⟩ := e.surjective i
  exact ⟨a,h,k⟩

lemma reindex_simple (h : u.Simple) (e : I ≃ E) : (u.reindex e).Simple :=
  ⟨fun i => h.inj (e i), fun i j _ _ n a b c d =>
    e.injective (h.unique (e := e i) (f := e j) n a b c d)⟩

lemma reindex_divisible [Fintype E] [Fintype I] [Fintype V] {k : ℕ} (h : u.Simple)
    (f : u.Divisible k) (e : I ≃ E) : (u.reindex e).Divisible k := by
  intro x
  have hx := f x
  rwa [degree_neighbors h,← u.reindex_rel e,← degree_neighbors (u.reindex_simple h e)] at hx

end Ports

end
end TorsionRealization.Design
