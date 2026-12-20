import SmallPairs

/-!
# Binary labels at eight and ten

A rich point has valence at least six, and a full point has valence
`r - 2`. At eight these notions agree. Every active pair joins two rich
points and has at least one full endpoint. We use the same counting
argument at both parameters.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  (D : Diagram r P V B)

def rich (a : V → ZMod 2) := univ.filter fun i => 6 ≤ D.valence a i

def full (a : V → ZMod 2) := univ.filter fun i => D.valence a i = r - 2

variable {a : V → ZMod 2} {i j : P} {e : V}

@[simp] theorem mem_rich : i ∈ D.rich a ↔ 6 ≤ D.valence a i := by simp [rich]

@[simp] theorem mem_full : i ∈ D.full a ↔ D.valence a i = r - 2 := by simp [full]

theorem full_rich (hr : 8 ≤ r) (a : V → ZMod 2) : D.full a ⊆ D.rich a := by
  intro i hi
  rw [D.mem_full] at hi
  rw [D.mem_rich, hi]
  omega

/-- Nonpair lines use one extra point beyond those consumed by shared lines. -/
theorem shared_nonpair (hi : i ∈ D.line e) (he : 3 ≤ (D.line e).card) :
    (D.shared i).card + 1 ≤ r - 1 := by
  have hem := D.mem_shared.mpr ⟨D.mem_line.mp hi, show 2 ≤ (D.line e).card by omega⟩
  have hs : ((D.shared i).erase e).card ≤
      ∑ f ∈ (D.shared i).erase e, ((D.line f).card - 1) := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun f hf => Nat.le_sub_one_of_lt (D.mem_shared.mp (mem_erase.mp hf).2).2
  have ht := sum_le_sum_of_subset (f := fun f => (D.line f).card - 1)
    (show D.shared i ⊆ D.star i from filter_subset _ _)
  rw [D.star_budget, ← sum_erase_add _ _ hem] at ht
  have := card_erase_add_one hem
  omega

variable {D}

/-- This combines the binary cases below the threshold. -/
theorem Solution.binary_small_zero (ha : D.Solution a) (hr : r ≤ 7) : a = 0 := by
  by_contra hn
  obtain ⟨e, he, hk⟩ := ha.binary_pair (by omega) hn
  obtain ⟨i, j, hij, hl⟩ := card_eq_two.mp hk
  have h := ha.pair_lower he hij hl
  have := ha.valence_bound i
  have := ha.valence_bound j
  have := Nat.even_iff.mp (ha.binary_even i)
  have := Nat.even_iff.mp (ha.binary_even j)
  have hr' : Even r := by
    have hx : a e = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ he
    have h' := ha.annihilate e
    rw [hx, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h'
    exact even_iff_two_dvd.mpr h'
  rw [Nat.even_iff] at hr'
  omega

/-- For the two even parameters just below twelve. -/
theorem Solution.binary_bound (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (i : P) :
    D.valence a i ≤ r - 2 := by
  have := ha.valence_bound i
  have := Nat.even_iff.mp (ha.binary_even i)
  omega

theorem Solution.binary_pair_data (ha : D.Solution a) (hr : r = 8 ∨ r = 10)
    (he : a e ≠ 0) (hij : i ≠ j) (hl : D.line e = {i, j}) :
    i ∈ D.rich a ∧ j ∈ D.rich a ∧ (i ∈ D.full a ∨ j ∈ D.full a) := by
  have h := ha.pair_lower he hij hl
  have := ha.binary_bound hr i
  have := ha.binary_bound hr j
  have := Nat.even_iff.mp (ha.binary_even i)
  have := Nat.even_iff.mp (ha.binary_even j)
  simp only [D.mem_rich, D.mem_full]
  omega

theorem Solution.others_rich (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (i : P) :
    D.others i (D.pairs a i) ⊆ D.rich a := by
  intro j hj
  obtain ⟨f, hf, hji, hj'⟩ := D.mem_others.mp hj
  obtain ⟨hf', hk⟩ := D.mem_pairs.mp hf
  obtain ⟨hi, hn⟩ := D.mem_live.mp hf'
  exact (ha.binary_pair_data hr hn hji.symm
    (D.pair_points (D.mem_line.mpr hi) hj' hji.symm hk)).2.1

theorem Solution.others_full (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (hi : i ∉ D.full a) :
    D.others i (D.pairs a i) ⊆ D.full a := by
  intro j hj
  obtain ⟨f, hf, hji, hj'⟩ := D.mem_others.mp hj
  obtain ⟨hf', hk⟩ := D.mem_pairs.mp hf
  obtain ⟨hi', hn⟩ := D.mem_live.mp hf'
  exact (ha.binary_pair_data hr hn hji.symm
    (D.pair_points (D.mem_line.mpr hi') hj' hji.symm hk)).2.2.resolve_left hi

theorem Solution.full_exists (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (hn : a ≠ 0) :
    (D.full a).Nonempty := by
  obtain ⟨e, he, hk⟩ := ha.binary_pair (by omega) hn
  obtain ⟨i, j, hij, hl⟩ := card_eq_two.mp hk
  exact (ha.binary_pair_data hr he hij hl).2.2.elim
    (fun hi => ⟨i, hi⟩) (fun hj => ⟨j, hj⟩)

theorem Solution.pairs_rich (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (hi : i ∈ D.rich a) :
    (D.pairs a i).card + 1 ≤ (D.rich a).card := by
  have hs : insert i (D.others i (D.pairs a i)) ⊆ D.rich a :=
    insert_subset hi (ha.others_rich hr i)
  have hc := card_le_card hs
  rw [card_insert_of_notMem (D.self_notMem_others _ _), D.others_pairs_card] at hc
  exact hc

theorem Solution.rich_lower (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (hn : a ≠ 0) :
    r - 2 ≤ (D.rich a).card := by
  obtain ⟨i, hi⟩ := ha.full_exists hr hn
  have hp := ha.pairs_rich hr (D.full_rich (by omega) a hi)
  rw [D.mem_full] at hi
  exact hi.symm.trans_le ((ha.nearly_max (i := i) (by omega)).trans hp)

theorem Solution.full_lower (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (hn : a ≠ 0) :
    3 ≤ (D.full a).card := by
  by_cases hs : D.rich a ⊆ D.full a
  · exact le_trans (by omega : 3 ≤ r - 2) ((ha.rich_lower hr hn).trans (card_le_card hs))
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hs
  have hh := card_le_card (ha.others_full hr hi')
  rw [D.others_pairs_card] at hh
  rw [D.mem_rich] at hi
  have hp : D.valence a i * 2 ≤ r - 1 + (D.pairs a i).card := ha.pairs_bound i
  omega

end
end TorsionRealization.Small.Diagram
