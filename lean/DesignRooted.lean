import DesignResidueSwitch

/-!
# An absorber with an independent boundary

First absorb a disjoint copy of the prescribed graph. A transformer
connects that copy to the boundary. Each transformer edge touches a
fresh vertex, so the only pairs on the boundary are the ones we add
when the switch is on.
-/
namespace TorsionRealization.Design.Residue
open Function Finset
open scoped Classical
noncomputable section

variable {B E U : Type} {d s : ℕ} {X : B → B → Prop}

private lemma count_pairs [Fintype B] [Fintype E] {u : Ports E B} (hu : u.Simple) :
    ∑ b, hits (u.rel b) = Fintype.card E * 2 := by
  calc
    _ = ∑ b, hits (fun e => u.atEdge e b) := by
      refine sum_congr rfl fun b _ => ?_
      rw [← Ports.degree_neighbors hu,Ports.degree_eq,hits.eq_card]
    _ = ∑ e, hits (u.atEdge e) := by unfold hits; exact sum_comm
    _ = _ := by simp [Ports.count_ends hu]

/-- Compare with a disjoint union of precisely as many cliques as the
total degree allows. -/
private theorem ordinary [Fintype B] [Fintype E] {u : Ports E B} (hu : u.Simple)
    (du : u.Divisible (s+1)) (ht : (s+2)*(s+1) ∣ ∑ b, hits (u.rel b)) :
    Nonempty (Absorber (s+2) u.rel) := by
  let D := Fin (s+2)
  let w := Pair.ends D
  have sw : w.Simple := Pair.simple D
  have degree (x : D) : hits (w.rel x) = s+1 := by
    rw [show w.rel x = fun y => x ≠ y from funext fun _ => propext (Pair.complete _ _),
      hits_off,Fintype.card_fin]
    rfl
  have dw : w.Divisible (s+1) := by
    intro x
    rw [Ports.degree_neighbors sw,degree]
  have hw : Has (s+2) w.rel :=
    (Has.single (univ : Finset D) (by simp [D])).mono_eq
      fun x y => by simp [w,Pair.complete]
  have size : (s+2)*(s+1) = Fintype.card (Pair D) * 2 := by
    rw [← count_pairs sw]
    simp [degree,D]
  obtain ⟨m,hm⟩ := ht
  rw [count_pairs hu,size] at hm
  let v := w.copiesOf (Fin m)
  let e : E ≃ Fin m × Pair D := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [hm]
    ac_rfl)
  refine Ports.absorb hu du (v.reindex_simple (w.copies_simple sw _) e)
    (v.reindex_divisible (w.copies_simple sw _) (w.copies_divisible dw _) e) ?_
  rw [Ports.reindex_rel,show v.rel = copies (Fin m) w.rel from w.copies_rel _]
  exact hw.copies

private lemma extract_switch {R : B ⊕ U → B ⊕ U → Prop}
    (off : Has d R) (active : Has d (fun x y => along .inl X x y ∨ R x y))
    (dis : ∀ b c, ¬ R (.inl b) (.inl c)) :
    ∃ (P : B → U → Prop) (Y : U → U → Prop), Switch d X P Y := by
  have sym (u : U) (b : B) : R (.inr u) (.inl b) ↔ R (.inl b) (.inr u) := by
    obtain ⟨_,_,h⟩ := off
    rw [← h,← h]
    exact ⟨shadow.symm,shadow.symm⟩
  refine ⟨fun b u => R (.inl b) (.inr u),fun u v => R (.inr u) (.inr v),
    off.mono_eq ?_,active.mono_eq ?_⟩
  · rintro (b|u) (c|v) <;> simp [blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4,empty,dis,sym]
  · rintro (b|u) (c|v) <;> simp [blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4,along,dis,sym]

/-- In the off state the transformer consumes the marked copy, leaving
the after packing. In the on state it consumes the boundary graph, so
the entire before packing is available. -/
private theorem move_boundary [Fintype B] [Fintype E] {u : Ports E B} (hu : u.Simple)
    (du : u.Divisible (s+1)) (A : Absorber (s+2) u.rel) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (P : B → U → Prop) (Y : U → U → Prop),
      Switch (s+2) u.rel P Y := by
  -- An isolated point makes the auxiliary set nonempty even for empty B.
  let U := A.V ⊕ (E × Fin s) ⊕ Unit
  let V := B ⊕ U
  let i : B ↪ V := .inl
  let j : A.V ↪ V := Embedding.inl.trans .inr
  let k := A.mark.trans j
  let z : E × Fin s ↪ V := Embedding.inl.trans (Embedding.inr.trans .inr)
  have fi : (u.embed i).Fresh z := fun _ _ _ e => by cases e
  have fk : (u.embed k).Fresh z := fun _ _ _ e => by cases e
  have ap : Apart (u.embed i).Occupied (u.embed k).Occupied := by
    rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩
    cases e
  let f : V → V := Sum.elim k Sum.inr
  obtain ⟨T,hi,hk,supp⟩ := Ports.transformer (hu.embed i) (hu.embed k)
    fi fk ap (du.embed i) f (fun _ _ => rfl)
  rw [Ports.embed_rel] at hi hk
  let H (x y : V) := along k u.rel x y ∨ along j (shadow A.after) x y
  have hh : Has (s+2) H := by
    have orig : Has (s+2) (fun x y => along A.mark u.rel x y ∨ shadow A.after x y) := by
      refine ⟨A.before,A.packed,fun x y => ?_⟩
      simp only [A.remove]
      have := A.contains x y
      tauto
    have h := orig.push j
    rw [along.trans] at h
    exact h
  have avoid {x y} (t : T x y) (h : H x y) : False := by
    rcases h with ⟨a,b,rfl,rfl,_⟩|⟨a,b,rfl,rfl,_⟩ <;>
      rcases supp _ _ t with ⟨⟨_,e⟩,_⟩|⟨⟨_,e⟩,_⟩ <;> cases e
  let R x y := T x y ∨ H x y
  have off : Has (s+2) R := by
    have aft : Has (s+2) (shadow A.after) := ⟨_,A.replaced,fun _ _ => Iff.rfl⟩
    refine (hk.join (aft.embed j) ?_).mono_eq (by intro x y; unfold R H; tauto)
    intro x y h a
    rcases h with h|h
    · change along (A.mark.trans j) u.rel x y at h
      rw [← along.trans] at h
      exact along.disjoint (fun a b r m => ((A.remove a b).mp m).2 r) j h a
    exact avoid h (.inr a)
  have active : Has (s+2) (fun x y => along i u.rel x y ∨ R x y) := by
    refine (hi.join hh ?_).mono_eq (by intro x y; exact or_assoc)
    rintro _ _ (⟨a,b,rfl,rfl,_⟩|t) h
    · rcases h with ⟨_,_,e,_,_⟩|⟨_,_,e,_,_⟩ <;> cases e
    exact avoid t h
  refine ⟨U,inferInstance,⟨.inr (.inr ())⟩,extract_switch off active ?_⟩
  rintro b c (t|⟨_,_,e,_,_⟩|⟨_,_,e,_,_⟩)
  · rcases supp _ _ t with ⟨⟨_,e⟩,_⟩|⟨⟨_,e⟩,_⟩ <;> cases e
  · cases e
  · cases e

/-- The boundary can be switched from empty to any admissible graph
while all other pairs stay fixed. -/
theorem rooted {B : Type} [Fintype B] {d : ℕ} (hd : 3 ≤ d)
    {X : B → B → Prop} (hx : Admissible d X) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (P : B → U → Prop) (Y : U → U → Prop),
      Switch d X P Y := by
  obtain ⟨s,rfl⟩ : ∃ s, d = s+2 := ⟨d-2,by omega⟩
  obtain ⟨E,_,u,hu,rfl⟩ := ports_of_relation hx.sep hx.sym
  have du : u.Divisible (s+1) := by
    intro b
    rw [Ports.degree_neighbors hu]
    exact hx.deg b
  obtain ⟨A⟩ := ordinary hu du hx.total
  exact move_boundary hu du A

end
end TorsionRealization.Design.Residue
