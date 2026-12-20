import BlocksPartition
import Mathlib.Data.Fintype.Prod

/-! # Core stars via Steiner quasigroups

Use the full set A × X first. There is one block per index, one block
of all zero labels, and a triple for every remaining pair. We later
delete some of the zero labels. This lets the index of the zero label
itself specify the parallel class of opposite pairs. In particular no
separate choice of a spread in the binary subgroup is necessary.
-/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section

/-- A Steiner triple system, encoded by its symmetric third-point operation. -/
structure Steiner (X : Type) where
  op : X → X → X
  idem : ∀ x, op x x = x
  comm : ∀ x y, op x y = op y x
  cancel : ∀ x y, op x (op x y) = y

namespace Steiner
variable {X : Type} (s : Steiner X)

lemma left_ne {x y : X} (ne : x ≠ y) : s.op x y ≠ x := by
  intro h
  apply ne
  have e := s.cancel x y
  rwa [h, s.idem] at e

lemma right_ne {x y : X} (ne : x ≠ y) : s.op x y ≠ y := by
  rw [s.comm]
  exact s.left_ne ne.symm

end Steiner

/-- A transversal rule may depend on the labels. The case of two zero
labels is already dealt with by a separate block and needs no symmetry. -/
structure Rule (A X : Type) [AddCommGroup A] where
  op : A → A → X → X → X
  idem : ∀ a b x, op a b x x = x
  comm : ∀ a b, a ≠ 0 ∨ b ≠ 0 → ∀ x y, op a b x y = op b a y x
  cancel : ∀ a b x y, op a (-(a+b)) x (op a b x y) = y

def Steiner.rule {X A : Type} [AddCommGroup A] (s : Steiner X) : Rule A X :=
  ⟨fun _ _ => s.op,fun _ _ => s.idem,fun _ _ _ => s.comm,fun _ _ => s.cancel⟩

namespace Rule
variable {X A : Type} [AddCommGroup A] (r : Rule A X)

lemma left_ne (a b : A) {x y : X} (h : x ≠ y) : r.op a b x y ≠ x := by
  intro he
  have p := r.cancel a b x y
  rw [he,r.idem] at p
  exact h p

lemma right_ne {a b : A} (h : a ≠ 0 ∨ b ≠ 0) {x y : X} (ne : x ≠ y) :
    r.op a b x y ≠ y := by
  rw [r.comm a b h]
  exact r.left_ne _ _ ne.symm

end Rule

namespace Core
variable {A X : Type} [AddCommGroup A] [Fintype A] [Fintype X]

def fiber (A : Type) [Fintype A] (x : X) : Finset (A × X) :=
  univ.image fun a => (a,x)

def zeroes (A X : Type) [Zero A] [Fintype X] : Finset (A × X) :=
  univ.image fun x => (0,x)

omit [AddCommGroup A] [Fintype X] in
@[simp] lemma mem_fiber {i : A × X} {x : X} : i ∈ fiber A x ↔ i.2 = x := by
  simp [fiber, Prod.ext_iff, eq_comm]

omit [Fintype A] in
@[simp] lemma mem_zeroes {i : A × X} : i ∈ zeroes A X ↔ i.1 = 0 := by
  simp [zeroes, Prod.ext_iff, eq_comm]

omit [AddCommGroup A] [Fintype X] in
@[simp] lemma card_fiber (x : X) : (fiber A x).card = Fintype.card A := by
  rw [fiber, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ]

omit [Fintype A] in
@[simp] lemma card_zeroes : (zeroes A X).card = Fintype.card X := by
  rw [zeroes, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ]

section
omit [Fintype A] [Fintype X]
variable (s : Rule A X)

/-- Pair types that require a transversal triple. -/
def Cross (i j : A × X) := i.2 ≠ j.2 ∧ (i.1 ≠ 0 ∨ j.1 ≠ 0)

def third (i j : A × X) : A × X := (-(i.1 + j.1),s.op i.1 j.1 i.2 j.2)

def trio (i j : A × X) : Finset (A × X) := {i,j,third s i j}

variable {i j k : A × X}

lemma third_comm (c : Cross i j) : third s i j = third s j i := by
  rw [third,third,s.comm i.1 j.1 c.2, add_comm]

lemma third_cancel (i j : A × X) : third s i (third s i j) = j := by
  simp only [third, s.cancel]
  simp

lemma trio_comm (c : Cross i j) : trio s i j = trio s j i := by
  rw [trio, trio, third_comm s c, Finset.insert_comm]

lemma trio_flip (i j : A × X) : trio s i (third s i j) = trio s i j := by
  rw [trio, third_cancel, trio, Finset.pair_comm (third s i j)]

lemma Cross.swap (c : Cross i j) : Cross j i := ⟨c.1.symm,c.2.symm⟩

lemma Cross.change (c : Cross i j) : Cross i (third s i j) := by
  refine ⟨(s.left_ne _ _ c.1).symm, ?_⟩
  by_cases h : i.1 = 0
  · right
    simpa [third, h] using c.2.resolve_left (not_not.mpr h)
  · exact Or.inl h

lemma Cross.ne (c : Cross i j) : i ≠ j := fun e => c.1 (congrArg Prod.snd e)

lemma Cross.last_ne (c : Cross i j) : j ≠ third s i j :=
  fun e => s.right_ne c.2 c.1 (congrArg Prod.snd e).symm

lemma trio_size (h : Cross i j) : (trio s i j).card = 3 := by
  simp [trio, h.ne, (h.change s).ne, h.last_ne s]

lemma trio_pair (h : Cross i j) {u v : A × X} (hu : u ∈ trio s i j)
    (hv : v ∈ trio s i j) (hne : u ≠ v) : Cross u v ∧ trio s u v = trio s i j := by
  have crossjk : Cross j (third s i j) := by rw [third_comm s h]; exact h.swap.change s
  have ejk : trio s j (third s i j) = trio s i j := by
    rw [third_comm s h, trio_flip, trio_comm s h.swap]
  simp only [trio, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · contradiction
  · exact ⟨h,rfl⟩
  · exact ⟨h.change s, trio_flip _ _ _⟩
  · exact ⟨h.swap, trio_comm s h.swap⟩
  · contradiction
  · exact ⟨crossjk,ejk⟩
  · exact ⟨(h.change s).swap,(trio_comm s (h.change s).swap).trans (trio_flip _ _ _)⟩
  · exact ⟨crossjk.swap,(trio_comm s crossjk.swap).trans ejk⟩
  · contradiction

end

variable (s : Rule A X) {i j : A × X}

def full : Finset (Finset (A × X)) :=
  univ.filter fun b => (∃ x, b = fiber A x) ∨ b = zeroes A X ∨
    ∃ i j, Cross i j ∧ b = trio s i j

@[simp] lemma in_full {b : Finset (A × X)} :
    b ∈ full s ↔ (∃ x, b = fiber A x) ∨ b = zeroes A X ∨
      ∃ i j, Cross i j ∧ b = trio s i j := by simp [full]

lemma fiber_in (x : X) : fiber A x ∈ full s := (in_full s).mpr (.inl ⟨_,rfl⟩)
lemma zeroes_in : zeroes A X ∈ full s := (in_full s).mpr (.inr (.inl rfl))
lemma trio_in (h : Cross i j) : trio s i j ∈ full s :=
  (in_full s).mpr (.inr (.inr ⟨_,_,h,rfl⟩))

lemma determined {b} (hb : b ∈ full s) (hi : i ∈ b) (hj : j ∈ b) (ne : i ≠ j) :
    b = if i.2 = j.2 then fiber A i.2 else
      if i.1 = 0 ∧ j.1 = 0 then zeroes A X else trio s i j := by
  rcases (in_full s).mp hb with ⟨x,rfl⟩ | rfl | ⟨a,c,h,rfl⟩
  · have ix := mem_fiber.mp hi
    simp [ix,mem_fiber.mp hj]
  · have ig := mem_zeroes.mp hi
    have jg := mem_zeroes.mp hj
    have neq : i.2 ≠ j.2 := fun k => ne (Prod.ext (ig.trans jg.symm) k)
    simp [ig,jg,neq]
  · obtain ⟨h',e⟩ := trio_pair s h hi hj ne
    have no : ¬ (i.1 = 0 ∧ j.1 = 0) := fun g => h'.2.elim (· g.1) (· g.2)
    rw [if_neg h'.1, if_neg no, e]

theorem full_partition [Nonempty X] : PairPartition univ (full s) := by
  apply PairPartition.build
  · intro b hb
    rcases (in_full s).mp hb with ⟨x,rfl⟩ | rfl | ⟨i,j,_,rfl⟩
    · exact ⟨(0,x),mem_fiber.mpr rfl⟩
    · exact ⟨(0,Classical.arbitrary X),mem_zeroes.mpr rfl⟩
    · exact ⟨i,by simp [trio]⟩
  · exact fun _ _ => subset_univ _
  · intro i _ j _ _
    by_cases h : i.2 = j.2
    · exact ⟨_,fiber_in s i.2,mem_fiber.mpr rfl,mem_fiber.mpr h.symm⟩
    by_cases k : i.1 = 0 ∧ j.1 = 0
    · exact ⟨_,zeroes_in s,mem_zeroes.mpr k.1,mem_zeroes.mpr k.2⟩
    have c : Cross i j := ⟨h,by tauto⟩
    exact ⟨_,trio_in s c,by simp [trio]⟩
  · intro i j ne b c hb hc bi bj ci cj
    exact (determined s hb bi bj ne).trans (determined s hc ci cj ne).symm
end Core
end
end TorsionRealization
