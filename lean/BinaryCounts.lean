import BinaryLabels
import BlocksSizes
import TorsionTransfer
import Mathlib.Data.Sym.Card

/-!
# Rank sequence and binary weight of the glued examples

The total degree of the active graph is twice the Hamming weight.
Every extra incidence in a nonsingleton block saves one upper row.
-/
namespace TorsionRealization.Binary
open Finset Graph Matrix
open scoped Classical
noncomputable section

variable {r : ℕ} {P V : Type} [Fintype P] [Fintype V]

lemma count_lines (card : Fintype.card P = r) :
    Fintype.card (Line P) = (r+1)*r/2 + r := by
  rw [Fintype.card_sum, Sym2.card, card, Nat.choose_two_right, Nat.add_sub_cancel]

lemma reps_blocks {T : Finset V} {F : Finset (Finset V)} (h : PairPartition T F) :
    (∑ v, reps F v) = F.card + saving F := by
  have step (b) (hb : b ∈ F) : b.card = 1 + (b.card - 1) := by
    have := card_pos.mpr (h.nonempty _ hb)
    omega
  have eq (b : F) : (∑ v, @ite ℕ (v ∈ b.val) (Classical.propDecidable _) 1 0) = b.val.card :=
    hits.member _
  unfold reps hits
  rw [sum_comm]
  simp_rw [eq]
  rw [sum_coe_sort F (fun b => b.card),sum_congr rfl step,sum_add_distrib,saving]
  simp

lemma top_count {S : Stars r P V} (L : Layout S) :
    Fintype.card L.Top + (∑ p, saving (L.family p)) = Fintype.card V * r + r * (r + 1) := by
  have eq := L.count_top
  simp_rw [fun p => reps_blocks (L.partitions p)] at eq
  rw [sum_add_distrib] at eq
  omega

lemma count_selected [DecidableEq V] (S : Stars r P V) (E : Finset V) :
    (∑ p, (S.star p ∩ E).card) = ∑ i ∈ E, S.deg i := by
  simp only [Stars.deg,hits]
  rw [sum_comm (s := E)]
  refine sum_congr rfl fun p _ => ?_
  have e : @filter V (· ∈ S.star p) (fun _ => Classical.propDecidable _) E = S.star p ∩ E := by
    ext i
    simp [and_comm]
  rw [← e]
  exact @card_filter V (· ∈ S.star p) (fun _ => Classical.propDecidable _) E

/-- A rank sequence with the reflection recurrence starting at rank four. -/
def reflected (r m t : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => r
  | 2 => m
  | 3 => t
  | n + 4 => reflected r m t (n + 2) + r * reflected r m t (n + 3)

lemma sizes_of_count {S : Stars r P V} (L : Layout S) {m t : ℕ}
    (hm : Fintype.card V = m) (ht : Fintype.card L.Top = t) :
    L.sizes = reflected r m t := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rw [reflected]; rfl
    | 1 => rw [reflected]; exact S.points
    | 2 => rw [reflected]; exact hm
    | 3 => rw [reflected]; exact ht
    | n + 4 =>
      have h : L.sizes (n+4) = L.sizes (n+2) + r * L.sizes (n+3) := L.toPrefix.ranks_roll n
      rw [h,ih _ (by omega : n+2 < n+4),ih _ (by omega : n+3 < n+4),reflected]

def edgeRanks (r k : ℕ) : ℕ → ℕ :=
  let m := (r+1)*r/2 + r
  reflected r m (m*r + r*(r+1) - k)

namespace Plan
variable [DecidableEq P] (D : Plan r P)

lemma sizes : D.layout.sizes = edgeRanks r (∑ p, D.save p) := by
  apply sizes_of_count _ (count_lines D.points)
  have e := top_count D.layout
  have eq (p) : saving (D.layout.family p) = D.save p := D.saving_eq p
  simp_rw [eq, count_lines D.points] at e
  exact Nat.eq_sub_of_add_eq e

lemma ranks : OnRanks (edgeRanks r (∑ p, D.save p)) D.layout := by
  rw [← D.sizes]
  exact D.layout.on_sizes

lemma active_slots (p) :
    fan p ∩ Small.active D.indicator = if p ∈ D.live then D.S p else ∅ := by
  ext i
  rw [mem_inter,Small.mem_active]
  by_cases hi : i ∈ fan p
  · rw [D.tag_fan hi]
    by_cases hp : p ∈ D.live <;> by_cases hs : i ∈ D.S p <;> simp [hi,hp,hs]
  · have h : i ∉ D.S p := fun e => hi (D.S_sub p e)
    split <;> simp [hi,h]

lemma weight : 2 * (Small.active D.indicator).card = ∑ p ∈ D.live, (D.slots p).card := by
  let S := stars D.positive D.points
  let E := Small.active D.indicator
  have eq (i) (hi : i ∈ E) : S.deg i = 2 := by
    obtain ⟨p,hp,q,hq,rfl⟩ := D.tag_ne (Small.mem_active.mp hi)
    exact edge_deg_ne _ _ (by rintro rfl; exact D.noLoop _ hq)
  have left (p) : (S.star p ∩ E).card = if p ∈ D.live then (D.slots p).card else 0 := by
    change (fan p ∩ Small.active D.indicator).card = _
    rw [D.active_slots]
    split <;> simp
  have h := count_selected S E
  simp_rw [left] at h
  rw [sum_congr rfl eq, sum_const, smul_eq_mul,Nat.mul_comm, ← sum_filter,
    filter_mem_eq_inter, univ_inter] at h
  exact h.symm

end Plan
end
end TorsionRealization.Binary
