import SmallBinary

/-!
# At most one nonrich point

If a full point lies on an active nonpair, all its shared lines are
active. Each nonrich point must lie on this nonpair, which has size
three. Two nonrich points would therefore force every full point onto
their unique line.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {D : Diagram r P V B} {a : V → ZMod 2} {i j : P} {e : V}

theorem Solution.full_line (ha : D.Solution a) (hi : i ∈ D.full a)
    (he : e ∈ D.live a i) : (D.line e).card ≤ 3 := by
  obtain ⟨hi', he'⟩ := D.mem_live.mp he
  have := ha.line_valence he' (D.mem_line.mpr hi')
  rw [D.mem_full] at hi
  omega

theorem Solution.full_triple (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (hi : i ∈ D.full a)
    (he : e ∈ D.live a i) (hk : (D.line e).card ≠ 2) :
    (D.line e).card = 3 ∧ D.live a i = D.shared i ∧ (D.rich a)ᶜ ⊆ D.line e := by
  obtain ⟨hi', he'⟩ := D.mem_live.mp he
  have hk' : (D.line e).card = 3 := by
    have := ha.full_line hi he
    have := ha.line_size he'
    omega
  have hv := D.mem_full.mp hi
  have hs : D.live a i = D.shared i := by
    apply eq_of_subset_of_card_le (ha.live_shared i)
    have := D.shared_nonpair (D.mem_line.mpr hi') hk'.ge
    change (D.shared i).card ≤ D.valence a i
    omega
  refine ⟨hk', hs, ?_⟩
  intro j hj
  have hj' := mem_compl.mp hj
  have hij : i ≠ j := fun h => hj' (h ▸ (D.full_rich (by omega) a hi))
  obtain ⟨f, ⟨hf, hfj⟩, _⟩ := D.pair i j hij
  have hfi := D.mem_line.mpr hf
  have hfj' := D.mem_line.mpr hfj
  have hf' : f ∈ D.live a i := by
    rw [hs]
    apply D.mem_shared.mpr
    refine ⟨hf, ?_⟩
    exact (card_pair hij).symm.trans_le (card_le_card
      (by intro k hk; rcases mem_insert.mp hk with rfl | hk
          · exact hfi
          · rw [mem_singleton] at hk; exact hk.symm ▸ hfj'))
  have hkf : (D.line f).card ≠ 2 := fun h =>
    hj' ((ha.binary_pair_data hr (D.mem_live.mp hf').2 hij (D.pair_points hfi hfj' hij h)).2.1)
  rw [ha.nonpair_unique (by omega) he hk hf' hkf]
  exact hfj'

theorem Solution.full_needs_nonpair (ha : D.Solution a) (hr : r = 8 ∨ r = 10)
    (hi : i ∈ D.full a) (hs : (D.rich a).card ≤ r - 2) :
    ∃ e ∈ D.live a i, (D.line e).card ≠ 2 := by
  by_contra! hn
  have he : D.live a i = D.pairs a i :=
    Subset.antisymm (fun e he => D.mem_pairs.mpr ⟨he, hn e he⟩)
      (fun _ he => (D.mem_pairs.mp he).1)
  have hp := ha.pairs_rich hr (D.full_rich (by omega) a hi)
  rw [← he] at hp
  have hv : (D.live a i).card = r - 2 := D.mem_full.mp hi
  omega

theorem Solution.rich_almost (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (hn : a ≠ 0) :
    r - 1 ≤ (D.rich a).card := by
  by_contra! hs
  have hh := ha.rich_lower hr hn
  have hc : (D.rich a)ᶜ.card = 2 := by rw [card_compl, D.points]; omega
  obtain ⟨x, y, hxy, hS⟩ := card_eq_two.mp hc
  have hl (i : P) (hi : i ∈ D.full a) :
      ∃ e, D.line e = insert i (D.rich a)ᶜ := by
    obtain ⟨e, he, hk⟩ := ha.full_needs_nonpair hr hi (by omega)
    obtain ⟨hk', _, hsub⟩ := ha.full_triple hr hi he hk
    refine ⟨e, Eq.symm (eq_of_subset_of_card_le
      (insert_subset (D.mem_line.mpr (D.mem_live.mp he).1) hsub) ?_)⟩
    have hi' : i ∉ (D.rich a)ᶜ := notMem_compl.mpr (D.full_rich (by omega) a hi)
    rw [card_insert_of_notMem hi', hc, hk']
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp
    (show 1 < (D.full a).card by have := ha.full_lower hr hn; omega)
  obtain ⟨e, he⟩ := hl i hi
  obtain ⟨f, hf⟩ := hl j hj
  have hef : e = f :=
    D.line_eq_of_pair hxy (by rw [he, hS]; simp) (by rw [he, hS]; simp)
      (by rw [hf, hS]; simp) (by rw [hf, hS]; simp)
  subst f
  have hi' : i ∈ D.line e := by rw [he]; simp
  rw [hf, mem_insert] at hi'
  exact (mem_compl.mp (hi'.resolve_left hij)) (D.full_rich (by omega) a hi)

end
end TorsionRealization.Small.Diagram
