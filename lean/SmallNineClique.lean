import SmallNineData

/-!
# Every point has a centered positive triple

If all positive contacts at a point came from triangles, its four
neighbors together with the point would form a component of size five.
A point outside this component would need five more points in its closed
neighborhood, impossible on nine points.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  (D : Diagram 9 P V B)

def neighborhood (a : V → ZMod 3) (i : P) := insert i (D.others i (D.red a i))

variable {a : V → ZMod 3} {i j k : P} {e f : V}

@[simp] theorem mem_neighborhood :
    j ∈ D.neighborhood a i ↔ j = i ∨ ∃ e, a e = 1 ∧ i ∈ D.line e ∧ j ∈ D.line e := by
  rw [neighborhood, mem_insert, D.mem_others]
  by_cases h : j = i
  · exact iff_of_true (Or.inl h) (Or.inl h)
  rw [or_iff_right h, or_iff_right h]
  exact ⟨fun ⟨e, he, _, hj⟩ => ⟨e, (D.mem_red.mp he).2, (D.mem_red.mp he).1, hj⟩,
    fun ⟨e, he, hi, hj⟩ => ⟨e, D.mem_red.mpr ⟨hi, he⟩, h, hj⟩⟩

theorem neighborhood_symm (h : j ∈ D.neighborhood a i) : i ∈ D.neighborhood a j := by
  rcases D.mem_neighborhood.mp h with rfl | ⟨e, he, hi, hj⟩
  · exact D.mem_neighborhood.mpr (.inl rfl)
  · exact D.mem_neighborhood.mpr (.inr ⟨e, he, hj, hi⟩)

variable {D}

theorem Nine.neighborhood_card (h : D.Nine a) (i : P) : (D.neighborhood a i).card = 5 := by
  rw [neighborhood, card_insert_of_notMem (D.self_notMem_others i _)]
  rw [D.pair_others_card, h.red_card]
  · intro e he
    exact ⟨D.mem_line.mp (h.red_edge he).1, (h.red_edge he).2⟩

theorem Nine.triangle (h : D.Nine a) (hn : ¬∃ b, D.Center a i b)
    (he : a e = 1) (hf : a f = 1) (hef : e ≠ f)
    (hl : D.line e = {i, j}) (hl' : D.line f = {i, k}) :
    k ∈ D.neighborhood a j := by
  obtain ⟨b, hb, hb'⟩ := (D.meet_iff hef).mpr ⟨i, D.mem_line.mp (by rw [hl]; simp),
    D.mem_line.mp (by rw [hl']; simp)⟩
  have he' := D.mem_redBlock.mpr ⟨hb, he⟩
  have hf' := D.mem_redBlock.mpr ⟨hb', hf⟩
  have hs := (h.red_block he').resolve_left
    (one_lt_card.mpr ⟨e, he', f, hf', hef⟩).ne'
  have hns : ¬D.redBlock a b ⊆ D.red a i := fun hsub => hn ⟨b, hs, hsub⟩
  obtain ⟨g, hg, hng⟩ := not_subset.mp hns
  obtain ⟨hbg, hg'⟩ := D.mem_redBlock.mp hg
  have hi : i ∉ D.line g := fun hi => hng (D.mem_red.mpr ⟨hi, hg'⟩)
  exact D.mem_neighborhood.mpr (.inr ⟨g, hg', (D.pair_meet hl hb hbg).resolve_left hi,
    (D.pair_meet hl' hb' hbg).resolve_left hi⟩)

theorem Nine.neighborhood_eq (h : D.Nine a) (hn : ¬∃ b, D.Center a i b)
    (hj : j ∈ D.neighborhood a i) : D.neighborhood a i = D.neighborhood a j := by
  apply eq_of_subset_of_card_le _ ((h.neighborhood_card j).trans (h.neighborhood_card i).symm).le
  intro k hk
  by_cases hji : i = j
  · rwa [← hji]
  by_cases hki : i = k
  · rw [← hki]
    exact D.neighborhood_symm hj
  by_cases hjk : j = k
  · exact D.mem_neighborhood.mpr (.inl hjk.symm)
  obtain ⟨e, he, hi, hj'⟩ := (D.mem_neighborhood.mp hj).resolve_left (Ne.symm hji)
  obtain ⟨f, hf, hi', hk'⟩ := (D.mem_neighborhood.mp hk).resolve_left (Ne.symm hki)
  have hl := D.pair_points hi hj' hji (h.edge (by rw [he]; decide))
  have hl' := D.pair_points hi' hk' hki (h.edge (by rw [hf]; decide))
  apply h.triangle hn he hf _ hl hl'
  intro hef
  subst f
  rw [hl, mem_insert, mem_singleton] at hk'
  exact hk'.elim (Ne.symm hki) (Ne.symm hjk)

theorem Nine.has_center (h : D.Nine a) (i : P) : ∃ b, D.Center a i b := by
  by_contra hn
  have hlt : (D.neighborhood a i).card < (univ : Finset P).card := by
    rw [h.neighborhood_card, card_univ, D.points]
    decide
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hd : Disjoint (D.neighborhood a i) (D.neighborhood a k) := by
    apply disjoint_left.mpr
    intro j hj hj'
    exact hk (by rw [h.neighborhood_eq hn hj]; exact D.neighborhood_symm hj')
  have hu := card_le_univ (D.neighborhood a i ∪ D.neighborhood a k)
  rw [card_union_of_disjoint hd, h.neighborhood_card, h.neighborhood_card, D.points] at hu
  omega

end
end TorsionRealization.Small.Diagram
