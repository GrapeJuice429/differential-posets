import BlocksPartition
import Mathlib.Data.Finset.Powerset

/-!
# Binary stars and the replacement of disjoint four-sets

The partition before adding the outside lines consists of the four-sets
and all pairs of active lines that they do not cover.
-/
namespace TorsionRealization.Binary
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {S : Finset V} {R : Finset (Finset V)}

/-- Selected quartets whose six internal pairs are to be replaced. -/
structure Packing (S : Finset V) (R : Finset (Finset V)) : Prop where
  inside : ∀ q ∈ R, q ⊆ S
  size : ∀ q ∈ R, q.card = 4
  separate : ∀ ⦃q q'⦄, q ∈ R → q' ∈ R → ∀ ⦃i⦄, i ∈ q → i ∈ q' → q = q'

def marked (R : Finset (Finset V)) := R.biUnion id

def base (S : Finset V) (R : Finset (Finset V)) :=
  R ∪ ((S.powersetCard 2).filter fun b => ∀ q ∈ R, ¬b ⊆ q)

lemma mem_marked {i : V} : i ∈ marked R ↔ ∃ q ∈ R, i ∈ q := mem_biUnion

lemma mem_base {b : Finset V} :
    b ∈ base S R ↔ b ∈ R ∨ (b ⊆ S ∧ b.card = 2) ∧ ∀ q ∈ R, ¬b ⊆ q := by
  simp only [base, mem_union, mem_filter, mem_powersetCard]

lemma replaced {b} (h : b ∈ R) : b ∈ base S R := mem_base.mpr (.inl h)

lemma pair_mem {i j : V} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (h : ∀ q ∈ R, i ∈ q → j ∉ q) : {i, j} ∈ base S R := by
  refine mem_base.mpr (.inr ⟨⟨by simp [insert_subset_iff,hi,hj], by simp [ne]⟩, ?_⟩)
  exact fun q hq k => h q hq (k (by simp)) (k (by simp))

lemma free_pair {i j : V} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (free : i ∉ marked R) : {i, j} ∈ base S R :=
  pair_mem hi hj ne fun q hq hiq => (free (mem_marked.mpr ⟨q,hq,hiq⟩)).elim

lemma sub_pair_eq {i j : V} {b : Finset V} (ne : i ≠ j) (hi : i ∈ b) (hj : j ∈ b)
    (hc : b.card = 2) : b = {i,j} :=
  (eq_of_subset_of_card_le (show ({i,j} : Finset V) ⊆ b by simp [insert_subset_iff,hi,hj])
    (by simp [hc, ne])).symm

lemma unmodified {b} (h : b ∈ base S R) (hn : b ∉ R) :
    (b ⊆ S ∧ b.card = 2) ∧ ∀ q ∈ R, ¬b ⊆ q := (mem_base.mp h).resolve_left hn

namespace Packing

variable (h : Packing S R)
include h

lemma marked_subset : marked R ⊆ S := by
  intro i hi
  obtain ⟨q,hq,hi⟩ := mem_marked.mp hi
  exact h.inside q hq hi

lemma marked_card : (marked R).card = R.card * 4 := by
  have d : (R : Set (Finset V)).PairwiseDisjoint id := by
    intro b hb c hc ne
    exact disjoint_left.mpr fun _ hi hj => ne (h.separate hb hc hi hj)
  rw [marked, card_biUnion d]
  simp only [id_eq]
  rw [sum_congr rfl h.size]
  simp

lemma sizes {b} (hb : b ∈ base S R) : b.card = 2 ∨ b.card = 4 := by
  rcases mem_base.mp hb with hh | hh
  · exact .inr (h.size b hh)
  · exact .inl hh.1.2

lemma parts : PairPartition S (base S R) := by
  apply PairPartition.build
  · intro b hb
    exact card_pos.mp (by rcases h.sizes hb with e|e <;> omega)
  · intro b hb
    exact (mem_base.mp hb).elim (h.inside b) (fun k => k.1.1)
  · intro i hi j hj ne
    by_cases k : ∃ q ∈ R, i ∈ q ∧ j ∈ q
    · obtain ⟨q,hq,iq,jq⟩ := k
      exact ⟨q, replaced hq, iq, jq⟩
    · push_neg at k
      exact ⟨{i,j}, pair_mem hi hj ne k, by simp⟩
  · intro i j ne b c hb hc hi hj ki kj
    rcases mem_base.mp hb with hb | hb <;> rcases mem_base.mp hc with hc | hc
    · exact h.separate hb hc hi ki
    · exact (hc.2 b hb (by rw [sub_pair_eq ne ki kj hc.1.2]; simp [insert_subset_iff,hi,hj])).elim
    · exact (hb.2 c hc (by rw [sub_pair_eq ne hi hj hb.1.2]; simp [insert_subset_iff,ki,kj])).elim
    · exact (sub_pair_eq ne hi hj hb.1.2).trans (sub_pair_eq ne ki kj hc.1.2).symm

lemma pencil_card {i} (hi : i ∈ S) :
    reps (base S R) i + (if i ∈ marked R then 2 else 0) = S.card - 1 := by
  have eq (b) (hb : b ∈ pencil (base S R) i) :
      b.card - 1 = 1 + 2 * (if b ∈ R then 1 else 0) := by
    split
    · rename_i hr
      rw [h.size b hr]
    · rename_i hr
      rw [(unmodified (mem_pencil.mp hb).1 hr).1.2]
  have key : ((pencil (base S R) i).filter fun b => b ∈ R) = pencil R i := by
    ext b
    simp only [mem_filter, mem_pencil]
    exact ⟨fun k => ⟨k.2,k.1.2⟩, fun k => ⟨⟨replaced k.1,k.2⟩,k.1⟩⟩
  have hm : (pencil R i).card = if i ∈ marked R then 1 else 0 := by
    split
    · rename_i k
      obtain ⟨b,hb,ib⟩ := mem_marked.mp k
      apply card_eq_one.mpr
      refine ⟨b, ?_⟩
      ext c
      rw [mem_pencil, mem_singleton]
      exact ⟨fun l => h.separate l.1 hb l.2 ib, fun e => e ▸ ⟨hb,ib⟩⟩
    · rename_i k
      exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun b hb =>
        k (mem_marked.mpr ⟨b,mem_pencil.mp hb⟩))
  rw [← h.parts.pencil_sum hi, sum_congr rfl eq, sum_add_distrib, ← mul_sum,
    ← card_filter, key, hm, reps_eq_card]
  simp

/-- Two unreplaced slots determine a common class of exponent at most two. -/
theorem collapse {A : Type*} [AddCommGroup A] (a : V → A)
    (hrel : ∀ b ∈ base S R, ∑ i ∈ b, a i = 0) (hs : 3 ≤ S.card)
    (hr : 4 * R.card + 2 ≤ S.card) :
    ∃ x : A, x + x = 0 ∧ ∀ i ∈ S, a i = x := by
  have hfree : 1 < (S \ marked R).card := by
    rw [card_sdiff_of_subset h.marked_subset, h.marked_card]
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp hfree
  obtain ⟨us,fu⟩ := mem_sdiff.mp hu
  obtain ⟨vs,fv⟩ := mem_sdiff.mp hv
  have hex : ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
    by_contra! bad
    have sub : S ⊆ {u,v} := by
      intro w hw
      by_cases wn : w = u
      · simp [wn]
      · simp [bad w hw wn]
    have := card_le_card sub
    simp [ne] at this
    omega
  obtain ⟨w,hw,wu,wv⟩ := hex
  have pair {i j : V} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
      (free : i ∉ marked R) : a i + a j = 0 := by
    simpa [ne] using hrel _ (free_pair hi hj ne free)
  have eq := add_right_cancel ((pair us hw wu.symm fu).trans (pair vs hw wv.symm fv).symm)
  have h2 := pair us vs ne fu
  rw [← eq] at h2
  refine ⟨a u, h2, fun i hi => ?_⟩
  by_cases ie : u = i
  · rw [ie]
  exact add_left_cancel ((pair us hi ie fu).trans h2.symm)

end Packing
end
end TorsionRealization.Binary
