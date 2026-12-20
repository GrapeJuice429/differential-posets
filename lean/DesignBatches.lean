import DesignCliques

/-!
# Partitioning incident edges into batches

A batch contains k incident edges at one center. Two different batches
share at most one edge. Changing just the centers by an edge-bijective
graph homomorphism preserves this system.
-/
namespace TorsionRealization.Design.Ports
open Finset
open scoped Classical
noncomputable section
variable {V E I : Type} {k : ℕ} {u w : Ports E V}

/-- A partition of each incidence set. -/
structure Bins (u : Ports E V) (k : ℕ) (I : Type) where
  x : I → V
  edge : I → Fin k → E
  inject : ∀ i, Function.Injective (edge i)
  occurs : ∀ i j, u.atEdge (edge i j) (x i)
  cover : ∀ e v, u.atEdge e v → ∃ i, x i = v ∧ ∃ j, edge i j = e
  unique : ∀ ⦃i l e⦄, x i = x l → (∃ j, edge i j = e) → (∃ j, edge l j = e) → i=l

namespace Bins

theorem exists_bins [Fintype E] [Fintype V] (h : u.Divisible k) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Bins u k I) := by
  let m (x : V) := u.degree x / k
  let φ (x : V) : Fin (m x) × Fin k ≃ u.incident x := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.div_mul_cancel (h x))
  let I := Σ x : V, Fin (m x)
  let edge (i : I) (j : Fin k) := (φ i.1 (i.2,j)).val
  refine ⟨I,inferInstance,⟨⟨Sigma.fst,edge,?_,?_,?_,?_⟩⟩⟩
  · intro i a b e
    exact congrArg Prod.snd ((φ i.1).injective (Subtype.ext e))
  · intro i j
    exact (φ i.1 (i.2,j)).property
  · intro e x he
    obtain ⟨⟨i,j⟩,hij⟩ := (φ x).surjective ⟨e,he⟩
    exact ⟨⟨x,i⟩,rfl,j,congrArg Subtype.val hij⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩ e hxy ⟨i,hi⟩ ⟨j,hj⟩
    change x=y at hxy
    subst y
    have e : (a,i) = (b,j) := (φ x).injective (Subtype.ext (hi.trans hj.symm))
    rw [show a = b from congrArg Prod.fst e]

variable (b : Bins u k I)

lemma member {i e} (hi : ∃ j, b.edge i j = e) : u.atEdge e (b.x i) := by
  obtain ⟨j,rfl⟩ := hi
  exact b.occurs i j

lemma two_edges (h : u.Simple) {i l e f} (ne : e ≠ f)
    (ie : ∃ j, b.edge i j = e) (le : ∃ j, b.edge l j = e)
    (if' : ∃ j, b.edge i j = f) (lf : ∃ j, b.edge l j = f) : i=l := by
  by_cases he : b.x i = b.x l
  · exact b.unique he ie le
  exact (ne (h.unique he (b.member ie) (b.member le) (b.member if') (b.member lf))).elim

variable (f : V → V) (hm : ∀ e j, w e j = f (u e j))

include hm in
lemma goes {e v} (h : u.atEdge e v) : w.atEdge e (f v) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,hm _ _⟩

def move (hw : w.Simple) (hm : ∀ e j, w e j = f (u e j)) : Bins w k I where
  x i := f (b.x i)
  edge := b.edge
  inject := b.inject
  occurs i j := goes f hm (b.occurs i j)
  cover e v h := by
    obtain ⟨j,rfl⟩ := h
    obtain ⟨i,hi,hj⟩ := b.cover e _ (u.ends e j)
    exact ⟨i,by rw [hi,hm],hj⟩
  unique := by
    intro i l e eq hi hl
    apply b.unique _ hi hl
    obtain ⟨a,ha⟩ := b.member hi
    obtain ⟨c,hc⟩ := b.member hl
    have he : w e a = w e c := by rw [hm,hm,ha,hc]; exact eq
    rw [← ha,← hc,hw.inj _ he]

end Bins
end
end TorsionRealization.Design.Ports
