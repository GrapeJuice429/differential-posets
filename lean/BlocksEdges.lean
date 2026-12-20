import BlocksGlue
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Sym

/-!
# The complete graph prefix

Use a loop and a separate point for the two private vertices of each
star. Ordinary edges are unordered pairs with distinct ends.
-/
namespace TorsionRealization.Graph
open Finset
open scoped Classical
noncomputable section

variable {P : Type}

abbrev Line (P : Type) := Sym2 P ⊕ P

def edge (p q : P) : Line P := Sum.inl s(p,q)
def tip (p : P) : Line P := Sum.inr p

lemma swap (p q : P) : edge p q = edge q p := congrArg Sum.inl Sym2.eq_swap

lemma cases_line (u : Line P) {C : Line P → Prop} (h₁ : ∀ p q, C (edge p q))
    (h₂ : ∀ p, C (tip p)) : C u := by
  rcases u with (w | p)
  · exact Sym2.inductionOn w h₁
  exact h₂ p

lemma edge_inj (p : P) : Function.Injective (edge p) := by
  intro q x he
  simp only [edge, Sum.inl.injEq, Sym2.eq_iff] at he
  exact he.elim And.right fun h => h.2.trans h.1

variable [Fintype P]

def fan (p : P) : Finset (Line P) := insert (tip p) (univ.image (edge p))

@[simp] lemma edge_mem {p q x : P} : edge p q ∈ fan x ↔ x = p ∨ x = q := by
  simp only [fan, mem_insert, mem_image, mem_univ, true_and, edge, tip,
    Sum.inl.injEq, Sym2.eq_iff, reduceCtorEq, false_or]
  exact ⟨by rintro ⟨i,h⟩; exact h.imp And.left And.left,
    fun h => h.elim (fun e => ⟨q,Or.inl ⟨e,rfl⟩⟩) (fun e => ⟨p,Or.inr ⟨e,rfl⟩⟩)⟩

@[simp] lemma tip_mem {p x : P} : tip p ∈ fan x ↔ x = p := by
  simp [fan,tip,edge,eq_comm]

lemma size (p : P) : (fan p).card = Fintype.card P + 1 := by
  rw [fan, card_insert_of_notMem (by simp [edge, tip]), card_image_of_injective _ (edge_inj p),
    card_univ]

lemma intersection (p q : P) (ne : p ≠ q) :
    ∃! v, v ∈ fan p ∧ v ∈ fan q := by
  refine ⟨edge p q,by simp,?_⟩
  intro v
  refine cases_line v (C := fun w => w ∈ fan p ∧ w ∈ fan q → w = edge p q) ?_ ?_
  · intro x y h
    rcases edge_mem.mp h.1 with rfl|rfl <;> rcases edge_mem.mp h.2 with e|e <;>
      first | exact (ne e.symm).elim | rw [e] <;> first | rfl | exact swap _ _
  · intro x h
    exact (ne ((tip_mem.mp h.1).trans (tip_mem.mp h.2).symm)).elim

variable {r : ℕ} (hr : 0 < r) (card : Fintype.card P = r)

def stars (hr : 0 < r) (card : Fintype.card P = r) : Stars r P (Line P) where
  positive := hr
  points := card
  star := fan
  size := by intro p; rw [size,card]
  pair := intersection
  covered v := cases_line v (C := fun w => ∃ p, w ∈ fan p) (fun p _ => ⟨p,by simp⟩) (fun p => ⟨p,by simp⟩)

lemma edge_deg (p q : P) : (stars hr card).deg (edge p q) = ({p,q} : Finset P).card := by
  change hits (fun x => edge p q ∈ fan x) = _
  rw [hits.congr (q := fun x => x ∈ ({p,q} : Finset P)) (by intro x; simp), hits.member]

lemma edge_deg_ne {p q : P} (h : p ≠ q) : (stars hr card).deg (edge p q) = 2 :=
  (edge_deg hr card p q).trans (card_pair h)

lemma tip_deg (p : P) : (stars hr card).deg (tip p) = 1 := by
  change hits (fun x => tip p ∈ fan x) = _
  rw [hits.eq_one]
  exact ⟨p,by simp,fun _ h => tip_mem.mp h⟩

lemma deg_bound (v : Line P) : (stars hr card).deg v ≤ 2 := by
  refine cases_line v (C := fun w => (stars hr card).deg w ≤ 2) ?_ ?_
  · intro p q
    rw [edge_deg]
    by_cases h : p = q
    · simp [h]
    exact (card_pair h).le
  · intro p
    simp [tip_deg]

/-- The neighbors at a fixed point give all vertices except its two
private ones, each exactly once. -/
lemma count_fan (p : P) {a : Line P → Prop} (ht : ¬ a (tip p)) (hl : ¬ a (edge p p)) :
    hits (fun v : fan p => a v) = hits (fun q : {q : P // q ≠ p} => a (edge p q)) := by
  rw [hits.sub _ a, hits.eq_card]
  symm
  refine card_bij (fun q _ => edge p q) ?_ ?_ ?_
  · intro q h
    exact mem_filter.mpr ⟨by simp, (mem_filter.mp h).2⟩
  · intro q _ x _ e
    exact Subtype.ext (edge_inj p e)
  · intro v h
    obtain ⟨i,hv⟩ := mem_filter.mp h
    rcases mem_insert.mp i with rfl|he
    · contradiction
    obtain ⟨q,_,rfl⟩ := mem_image.mp he
    have ne : q ≠ p := by rintro rfl; contradiction
    exact ⟨⟨q,ne⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

end
end TorsionRealization.Graph
