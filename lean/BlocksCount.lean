import BlocksExtension
import Mathlib.Data.Fintype.Sigma

/-!
# Finite pair partitions and the singleton completion

A star and its blocks are finite sets. Blocks belonging to different stars
are indexed separately. Every shortfall in the replication of a vertex gives
a separate singleton row.
-/
namespace TorsionRealization
open Finset Matrix
open scoped Classical
noncomputable section

variable {V B : Type}

/-- The number of indices satisfying a predicate, with repeated rows counted
as distinct rows. -/
def hits {I : Type} [Fintype I] (p : I → Prop) : ℕ :=
  ∑ i, if p i then 1 else 0

namespace hits
variable {I J : Type} [Fintype I] [Fintype J]

lemma eq_card {p : I → Prop} [DecidablePred p] : hits p = (univ.filter p).card := by
  rw [card_filter]
  exact sum_congr rfl fun i _ => by split <;> simp_all

lemma eq_one {p : I → Prop} : hits p = 1 ↔ ∃! i, p i := by
  rw [eq_card, card_eq_one]
  simp only [Finset.ext_iff, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (hi i).2 rfl, fun j hj => (hi j).1 hj⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, fun j => ⟨h j, fun e => e.symm ▸ hi⟩⟩

lemma eq_zero {p : I → Prop} : hits p = 0 ↔ ∀ i, ¬p i := by
  simp [eq_card, filter_eq_empty_iff]

lemma congr {p q : I → Prop} (h : ∀ i, p i ↔ q i) : hits p = hits q :=
  congrArg hits (funext fun i => propext (h i))

lemma equiv (f : I ≃ J) {p : I → Prop} {q : J → Prop} (h : ∀ i, p i ↔ q (f i)) :
    hits p = hits q := by
  rw [congr h]
  exact f.sum_comp fun j => if q j then 1 else 0

lemma plus (p : I ⊕ J → Prop) :
    hits p = hits (fun i => p (.inl i)) + hits (fun j => p (.inr j)) :=
  Fintype.sum_sum_type _

lemma sigma {K : I → Type} [∀ i, Fintype (K i)] (p : (Σ i, K i) → Prop) :
    hits p = ∑ i, hits (fun x : K i => p ⟨i,x⟩) :=
  Fintype.sum_sigma _

omit [Fintype I] in
lemma sub (s : Finset I) (p : I → Prop) : hits (fun i : s => p i) = (s.filter p).card := by
  simp only [hits, card_filter]
  exact Finset.sum_coe_sort s (fun i => if p i then (1 : ℕ) else 0)

lemma member (s : Finset I) : hits (· ∈ s) = s.card := by
  simp [eq_card]

lemma all (p : I → Prop) (hp : ∀ x, p x) : hits p = Fintype.card I := by
  simp [hits, hp]

lemma bound (p : I → Prop) : hits p ≤ Fintype.card I := by
  rw [eq_card, ← card_univ]
  exact card_filter_le _ _

end hits

/-- Replication number in a local set of blocks. -/
def reps (F : Finset (Finset V)) (v : V) := hits fun b : F => v ∈ (b : Finset V)

structure PairPartition (S : Finset V) (F : Finset (Finset V)) : Prop where
  nonempty : ∀ b ∈ F, b.Nonempty
  inside : ∀ b ∈ F, b ⊆ S
  single : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃! b : F, i ∈ (b : Finset V) ∧ j ∈ (b : Finset V)

namespace PairPartition
variable {S : Finset V} {F : Finset (Finset V)} (h : PairPartition S F)
include h

lemma off {x : V} (hx : x ∉ S) : reps F x = 0 :=
  hits.eq_zero.2 fun b hb => hx (h.inside _ b.2 hb)

lemma count {x y : V} (hne : x ≠ y) :
    hits (fun b : F => x ∈ (b : Finset V) ∧ y ∈ (b : Finset V)) =
    if x ∈ S ∧ y ∈ S then 1 else 0 := by
  split
  · rename_i k
    exact hits.eq_one.mpr (h.single _ k.1 _ k.2 hne)
  · rename_i k
    exact hits.eq_zero.mpr fun b hb => k ⟨h.inside _ b.2 hb.1, h.inside _ b.2 hb.2⟩

end PairPartition

/-- A zero-one matrix from a relation. -/
def incidence (R : B → V → Prop) : Matrix B V ℤ :=
  Matrix.of fun b v => if R b v then 1 else 0

lemma incidence_dot [Fintype B] (s t : B → Prop) :
    (∑ b, (if s b then (1:ℤ) else 0) * (if t b then 1 else 0)) =
      (hits fun b => s b ∧ t b : ℕ) := by
  unfold hits
  push_cast
  refine sum_congr rfl fun b _ => ?_
  by_cases hs : s b <;> by_cases ht : t b <;> simp [hs, ht]

lemma incidence_binary (R : B → V → Prop) : Differential.Splice.Binary (ratInc (incidence R)) := by
  intro i j
  by_cases h : R i j <;> simp [ratInc, incidence, h]

lemma incidence_rows {R : B → V → Prop} (h : ∀ b, ∃ v, R b v) :
    Differential.Splice.Rows (ratInc (incidence R)) := by
  intro b
  obtain ⟨v, hv⟩ := h b
  exact ⟨v, by simp [ratInc, incidence, hv]⟩
end
end TorsionRealization
