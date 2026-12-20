import SmallValence

/-!
# Active pairs and their endpoints

At a point of maximal valence every other point is joined by an active
pair. One below maximal valence there is room for at most one nonpair.
The binary case through twelve always has an active pair.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

/-- Other points on a specified set of lines through a point. -/
def others (i : P) (S : Finset V) := S.biUnion fun e => (D.line e).erase i

def pairs (a : V → A) (i : P) := (D.live a i).filter fun e => (D.line e).card = 2

variable {a : V → A} {i j : P} {e f : V} {S : Finset V}

@[simp] theorem mem_others :
    j ∈ D.others i S ↔ ∃ e ∈ S, j ≠ i ∧ j ∈ D.line e := by
  unfold others
  simp only [mem_biUnion, mem_erase]

@[simp] theorem self_notMem_others (i : P) (S : Finset V) : i ∉ D.others i S := by simp

@[simp] theorem mem_pairs :
    e ∈ D.pairs a i ↔ e ∈ D.live a i ∧ (D.line e).card = 2 := mem_filter

theorem others_card (h : S ⊆ D.star i) :
    (D.others i S).card = ∑ e ∈ S, ((D.line e).card - 1) := by
  unfold others
  rw [card_biUnion]
  · exact sum_congr rfl fun _ he => card_erase_of_mem (D.mem_line.mpr (h he))
  · intro e he f hf hef
    exact disjoint_left.mpr fun _ hj hj' => (mem_erase.mp hj).1
      (D.line_unique hef (mem_erase.mp hj).2 (mem_erase.mp hj').2
        (D.mem_line.mpr (h he)) (D.mem_line.mpr (h hf)))

theorem pair_others_card (h : ∀ e ∈ S, e ∈ D.star i ∧ (D.line e).card = 2) :
    (D.others i S).card = S.card := by
  rw [D.others_card (fun e he => (h e he).1), card_eq_sum_ones S]
  exact sum_congr rfl fun e he => by rw [(h e he).2]

theorem others_pairs_card (a : V → A) (i : P) :
    (D.others i (D.pairs a i)).card = (D.pairs a i).card :=
  D.pair_others_card fun _ he => ⟨(D.mem_live.mp (D.mem_pairs.mp he).1).1, (D.mem_pairs.mp he).2⟩

theorem pair_points (hi : i ∈ D.line e) (hj : j ∈ D.line e) (hne : i ≠ j)
    (hk : (D.line e).card = 2) : D.line e = {i, j} := by
  symm
  exact eq_of_subset_of_card_le (by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj) ((card_pair hne).trans hk.symm).symm.le

theorem pair_end (hi : i ∈ D.line e) (hk : (D.line e).card = 2) :
    ∃ j, i ≠ j ∧ D.line e = {i, j} := by
  have hc : ((D.line e).erase i).card = 1 := by rw [card_erase_of_mem hi, hk]
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((D.line e).erase i).card by omega)
  obtain ⟨hne, hj'⟩ := mem_erase.mp hj
  exact ⟨j, hne.symm, D.pair_points hi hj' hne.symm hk⟩

theorem line_eq_of_pair (hne : i ≠ j) (hi : i ∈ D.line e) (hj : j ∈ D.line e)
    (hi' : i ∈ D.line f) (hj' : j ∈ D.line f) : e = f :=
  by_contra fun h => hne (D.line_unique h hi hi' hj hj')

theorem has_label (hn : a ≠ 0) : ∃ i, 0 < D.valence a i := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hn
  obtain ⟨i, hi⟩ := D.line_nonempty e
  exact ⟨i, card_pos.mpr ⟨e, D.mem_live.mpr ⟨D.mem_line.mp hi, he⟩⟩⟩

theorem live_pos (he : a e ≠ 0) (hi : i ∈ D.line e) : 0 < D.valence a i :=
  card_pos.mpr ⟨e, D.mem_live.mpr ⟨D.mem_line.mp hi, he⟩⟩

variable {D}

theorem Solution.live_shared (ha : D.Solution a) (i : P) : D.live a i ⊆ D.shared i :=
  fun _ he => D.mem_shared.mpr ⟨(D.mem_live.mp he).1, ha.line_size (D.mem_live.mp he).2⟩

theorem Solution.maximal (ha : D.Solution a) (h : D.valence a i = r - 1) :
    D.live a i = D.shared i :=
  eq_of_subset_of_card_le (ha.live_shared i) ((D.shared_bound i).trans_eq h.symm)

theorem Solution.maximal_pair (ha : D.Solution a) (h : D.valence a i = r - 1)
    (hne : i ≠ j) : ∃ e, a e ≠ 0 ∧ D.line e = {i, j} := by
  obtain ⟨e, ⟨hi, hj⟩, _⟩ := D.pair i j hne
  have hi' := D.mem_line.mpr hi
  have hj' := D.mem_line.mpr hj
  have hk : 2 ≤ (D.line e).card :=
    (card_pair hne).symm.trans_le (card_le_card (by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi'
      · exact hj'))
  have he : e ∈ D.live a i := by rw [ha.maximal h]; exact D.mem_shared.mpr ⟨hi, hk⟩
  have ha' := (D.mem_live.mp he).2
  have hl := ha.line_valence ha' hi'
  have := D.positive
  exact ⟨e, ha', D.pair_points hi' hj' hne (by omega)⟩

theorem Solution.pair_lower (ha : D.Solution a) (he : a e ≠ 0) (hne : i ≠ j)
    (h : D.line e = {i, j}) : r + 4 ≤ D.valence a i + D.valence a j := by
  have hl := ha.line_lower he
  rw [h, card_pair hne, sum_pair hne] at hl
  exact hl

theorem Solution.nearly_max (ha : D.Solution a) (h : r ≤ D.valence a i + 2) :
    D.valence a i ≤ (D.pairs a i).card + 1 := by
  have hh : D.valence a i * 2 ≤ r - 1 + (D.pairs a i).card := ha.pairs_bound i
  have := D.positive
  omega

theorem Solution.nonpair_unique (ha : D.Solution a) (h : r ≤ D.valence a i + 2)
    (he : e ∈ D.live a i) (he' : (D.line e).card ≠ 2)
    (hf : f ∈ D.live a i) (hf' : (D.line f).card ≠ 2) : e = f := by
  let S := (D.live a i).filter fun g => (D.line g).card ≠ 2
  have h' : (D.pairs a i).card + S.card = D.valence a i := card_filter_partition _ _
  have ht := ha.nearly_max h
  exact card_le_one.mp (show S.card ≤ 1 by omega) e (mem_filter.mpr ⟨he, he'⟩)
    f (mem_filter.mpr ⟨hf, hf'⟩)

/-- A nonzero binary labeling through parameter twelve has an active pair. -/
theorem Solution.binary_pair {a : V → ZMod 2} (ha : D.Solution a) (hr : r ≤ 12)
    (hn : a ≠ 0) : ∃ e, a e ≠ 0 ∧ (D.line e).card = 2 := by
  by_contra! h
  obtain ⟨e, he⟩ := Function.ne_iff.mp hn
  change a e ≠ 0 at he
  have hr' := ha.parameter_six he
  have hs (i : P) : D.valence a i ≤ 4 := by
    have hv := Nat.even_iff.mp (ha.binary_even i)
    have hb := ha.all_large i (m := 2) fun f hf => by
      have ha' := (D.mem_live.mp hf).2
      have := ha.line_size ha'
      have := h f ha'
      omega
    omega
  have hk {f : V} (hf : a f ≠ 0) : r ≤ 2 * (D.line f).card := by
    have h' := sum_le_card_nsmul (D.line f) (fun i => D.valence a i) 4 (fun i _ => hs i)
    rw [nsmul_eq_mul, Nat.cast_id] at h'
    have := ha.line_lower hf
    omega
  have hs' (i : P) : D.valence a i ≤ 2 := by
    have hh := ha.all_large i (m := (r - 1) / 2) fun f hf => by
      have := hk (D.mem_live.mp hf).2
      omega
    have hv := Nat.even_iff.mp (ha.binary_even i)
    have hi := hs i
    by_contra! hl
    rw [show D.valence a i = 4 by omega] at hh
    omega
  have h' := sum_le_card_nsmul (D.line e) (fun i => D.valence a i) 2 (fun i _ => hs' i)
  rw [nsmul_eq_mul, Nat.cast_id] at h'
  have := ha.line_lower he
  omega

end
end TorsionRealization.Small.Diagram
