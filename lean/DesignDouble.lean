import DesignTransformer

/-!
# Two expansions give a common edge-bijective image

All old vertices can be identified after the second expansion.
The target is determined by the edge index type alone.
-/
namespace TorsionRealization.Design
open Function
open scoped Classical
noncomputable section
variable {E V W : Type} {s : ℕ}

lemma Has.push {d : ℕ} {R S : V → V → Prop} (h : Has d (fun x y => R x y ∨ S x y))
    (e : V ↪ W) : Has d (fun x y => along e R x y ∨ along e S x y) := by
  apply (h.embed e).mono_eq
  intro x y
  constructor
  · rintro ⟨i,j,k,l,r|r⟩
    · exact .inl ⟨i,j,k,l,r⟩
    · exact .inr ⟨i,j,k,l,r⟩
  · rintro (⟨i,j,k,l,r⟩|⟨i,j,k,l,r⟩)
    · exact ⟨i,j,k,l,.inl r⟩
    · exact ⟨i,j,k,l,.inr r⟩

lemma along.trans {X Y Z : Type} (e : X ↪ Y) (f : Y ↪ Z) (R : X → X → Prop) :
    along f (along e R) = along (e.trans f) R := by
  funext x y
  apply propext
  constructor
  · rintro ⟨i,j,h,k,a,b,rfl,rfl,u⟩
    exact ⟨a,b,h,k,u⟩
  · rintro ⟨a,b,h,k,u⟩
    exact ⟨_,_,h,k,a,b,rfl,rfl,u⟩

namespace Ports
variable (u : Ports E V)

lemma old_pair (x y : V) : (u.embed (.inl : V ↪ More V E s)).rel (.inl x) (.inl y) ↔
    u.rel x y := by
  rw [embed_rel]
  exact along.apply _ _ _ _

lemma old_only {x y : More V E s} (h : (u.embed .inl).rel x y) :
    ∃ a b, x = .inl a ∧ y = .inl b ∧ u.rel a b := by
  rw [embed_rel] at h
  obtain ⟨a,b,rfl,rfl,r⟩ := h
  exact ⟨a,b,rfl,rfl,r⟩

theorem expand_fill [Fintype E] (hu : u.Simple) (s : ℕ) :
    Has (s+2) (fun x y => along .inl u.rel x y ∨ (u.expand s).rel x y) := by
  let a : V ↪ More V E s := .inl
  let z : E × Fin s ↪ More V E s := .inr
  have fr : (u.embed a).Fresh z := fun _ _ _ => by simp [a,z,embed]
  apply (with_edges fr (hu.embed a)).mono_eq
  have left (x : V) (e : E) : (u.embed a).atEdge e (.inl x) ↔ u.atEdge e x :=
    u.embed_at a e x
  have right (v : E × Fin s) (e : E) : ¬(u.embed a).atEdge e (.inr v) := by
    simp [a,atEdge,embed]
  have nz (x : V) (e : E) : ¬ Seat z e (.inl x) := by simp [Seat,z]
  have eq (f : E) (i : Fin s) (e : E) : Seat z e (.inr (f,i)) ↔ e=f := by
    simp [Seat,z]
  intro x y
  rw [embed_rel]
  apply or_congr Iff.rfl
  rcases x with x|⟨e,i⟩ <;> rcases y with y|⟨f,j⟩
  · simp [Rails,Rail,Ring,nz,old_old]
  · simp [Rails,Rail,Ring,left,nz,eq,old_new]
  · rw [show (u.expand s).rel (.inr (e,i)) (.inl y) ↔
        (u.expand s).rel (.inl y) (.inr (e,i)) from ⟨rel_symm _,rel_symm _⟩]
    simp [Rails,Rail,Ring,left,nz,eq,old_new]
  · simp [Rails,Rail,Ring,right,eq,new_new]
    tauto

abbrev Stage (V E : Type) (s : ℕ) := More (More V E s) (Next E s) s

def start (V E : Type) (s : ℕ) : V ↪ Stage V E s :=
  Embedding.inl.trans Embedding.inl

def first (s : ℕ) : Ports (Next E s) (Stage V E s) :=
  (u.expand s).embed .inl

def double (s : ℕ) : Ports (Next (Next E s) s) (Stage V E s) :=
  (u.expand s).expand s

def bouquet (E : Type) (s : ℕ) : Ports (Next (Next E s) s) (Stage Unit E s) :=
  double (fun _ _ => ()) s

def collapse (V E : Type) (s : ℕ) : Stage V E s → Stage Unit E s :=
  Sum.map (Sum.map (fun _ => ()) id) id

lemma to_bouquet (s : ℕ) (e i) :
    bouquet E s e i = collapse V E s (u.double s e i) := by
  have h : expand (E := E) (fun _ _ => ()) s =
      fun a b => Sum.map (fun _ => ()) id (expand u s a b) := by
    funext a b
    exact u.expand_map (fun _ => ()) s a b
  unfold bouquet double collapse
  rw [h]
  exact (u.expand s).expand_map (Sum.map (fun _ => ()) id) s e i

lemma double_simple (s : ℕ) : (u.double s).Simple :=
  (u.expand s).simple_expand u.expanded_inj s

lemma double_divisible [Fintype V] [Fintype E] (hu : u.Simple) (h : u.Divisible (s+1)) :
    (u.double s).Divisible (s+1) :=
  divisible_expand (u.simple_expand hu.inj s) (divisible_expand hu h)

theorem first_fill [Fintype E] (hu : u.Simple) (s : ℕ) :
    Has (s+2) (fun x y => along (start V E s) u.rel x y ∨ (u.first s).rel x y) := by
  have h := (u.expand_fill hu s).push (.inl : More V E s ↪ Stage V E s)
  simp only [along.trans] at h
  simp only [first,embed_rel,start]
  exact h

theorem second_fill [Fintype E] (hu : u.Simple) (s : ℕ) :
    Has (s+2) (fun x y => (u.first s).rel x y ∨ (u.double s).rel x y) := by
  simp only [first,embed_rel]
  exact (u.expand s).expand_fill (u.simple_expand hu.inj s) s

lemma original_first_disjoint (x y : V) :
    ¬(u.first s).rel (start V E s x) (start V E s y) :=
  fun h => u.old_old _ _ (((u.expand s).old_pair _ _).mp h)

lemma double_separate {x y : Stage V E s} (h : along (start V E s) u.rel x y ∨
    (u.first s).rel x y) : ¬ (u.double s).rel x y := by
  rcases h with ⟨a,b,rfl,rfl,_⟩|k
  · exact (u.expand s).old_old _ _
  obtain ⟨_,_,rfl,rfl,_⟩ := (u.expand s).old_only k
  exact (u.expand s).old_old _ _

end Ports
end
end TorsionRealization.Design
