import BinaryChoice

/-!
# Local counts with singleton completion

A block of size k saves k−1 rows compared to the same number of
individual singleton rows. Counting ordered pairs from active slots
gives the total saving in a star.
-/
namespace TorsionRealization.Binary
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {S W : Finset V} {R : Finset (Finset V)} {pick : V → Finset V → Prop}

def saving (F : Finset (Finset V)) := ∑ b ∈ F, (b.card - 1)

/-- How many quartets belong to a chosen parallel class. -/
def selected (W : Finset V) (R : Finset (Finset V)) (pick : V → Finset V → Prop) :=
  ∑ q ∈ R, (added W pick q).card

lemma count_partners {T : Finset V} {F : Finset (Finset V)}
    (h : PairPartition T F) (sub : S ⊆ T) :
    ∑ b ∈ F, (b ∩ S).card * (b.card - 1) = S.card * (T.card - 1) := by
  have eq (b : Finset V) :
      (b ∩ S).card * (b.card - 1) = ∑ i ∈ S, if i ∈ b then b.card - 1 else 0 := by
    rw [← sum_filter]
    have hf : S.filter (· ∈ b) = b ∩ S := by ext i; simp [and_comm]
    rw [hf, sum_const, smul_eq_mul]
  simp_rw [eq]
  rw [sum_comm]
  have f (i) (hi : i ∈ S) :
      (∑ b ∈ F, if i ∈ b then b.card - 1 else 0) = T.card - 1 := by
    rw [← sum_filter]
    exact h.pencil_sum (sub hi)
  rw [sum_congr rfl f, sum_const, smul_eq_mul]

theorem Choice.saving_eq (k : Choice S W R pick) (h : Packing S R)
    (d : Disjoint S W) (non : W.Nonempty) :
    2 * saving (family S W R pick) + 6 * R.card + 2 * selected W R pick =
      S.card * ((S ∪ W).card - 1) + 2 * (W.card - 1) := by
  have total := count_partners (k.parts h d non) (S := S) subset_union_left
  rw [family, sum_insert (h.aug_not_out d), disjoint_iff_inter_eq_empty.mp d.symm, card_empty,
    zero_mul, zero_add, sum_image (h.aug_inj d)] at total
  rw [← total, saving, family, sum_insert (h.aug_not_out d), sum_image (h.aug_inj d), mul_add]
  have one (b) (hb : b ∈ base S R) :
      (augment W pick b ∩ S).card * ((augment W pick b).card - 1) =
        2 * ((augment W pick b).card - 1) + (if b ∈ R then 6 + 2 * (added W pick b).card else 0) := by
    rw [h.trim d hb, h.aug_card d hb]
    split
    · rename_i hr
      rw [h.size b hr]
      omega
    · rename_i hr
      rw [(unmodified hb hr).1.2, add_zero]
  have e : (base S R).filter (· ∈ R) = R := by
    ext b
    rw [mem_filter]
    exact ⟨And.right, fun hb => ⟨replaced hb,hb⟩⟩
  rw [sum_congr rfl one, sum_add_distrib, ← sum_filter, e, sum_add_distrib, sum_const, smul_eq_mul,
    ← mul_sum, ← mul_sum, selected]
  ring

lemma selected_empty : selected W ∅ pick = 0 := by simp [selected]

lemma selected_one {q : Finset V} {u : V} (hu : u ∈ W)
    (he : ∀ v ∈ W, pick v q ↔ v = u) : selected W {q} pick = 1 := by
  rw [selected, sum_singleton, card_eq_one]
  refine ⟨u,?_⟩
  ext v
  rw [mem_added, mem_singleton]
  exact ⟨fun hv => (he v hv.1).mp hv.2, by rintro rfl; exact ⟨hu,(he _ hu).mpr rfl⟩⟩

lemma selected_zero (he : ∀ q ∈ R, ∀ u ∈ W, ¬pick u q) :
    selected W R pick = 0 := by
  apply sum_eq_zero
  intro b hb
  exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun u hu =>
    he _ hb _ (mem_added.mp hu).1 (mem_added.mp hu).2)

end
end TorsionRealization.Binary
