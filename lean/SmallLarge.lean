import SmallPressureEquality

/-!
# Large pure points at twelve

A large point misses at most one other point. It cannot meet another
large point of a different label. This restricts how many large
neighbors a point of valence eleven can have in two different labels.
-/

namespace TorsionRealization.Small
noncomputable section
open Finset
open scoped Classical

theorem intersect_of_sum {P : Type} [Fintype P] {S T : Finset P}
    (h : Fintype.card P < S.card + T.card) : ∃ i ∈ S, i ∈ T := by
  have := card_union_add_card_inter S T
  have := card_le_univ (S ∪ T)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (S ∩ T).card by omega)
  exact ⟨i, mem_inter.mp hi⟩

namespace Diagram
variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {D : Diagram 12 P V B}
  {a : V → Bits} {i j k : P} {x y z : Bits}

theorem PairLabel.nonzero (h : D.PairLabel a i x) : x ≠ 0 := by
  obtain ⟨e, he, rfl⟩ := h
  exact (D.mem_live.mp (D.mem_pairs.mp he).1).2

theorem PairLabel.ends_nonempty (h : D.PairLabel a i x) : (D.ends a i x).Nonempty := by
  rw [← card_pos, D.end_card]
  obtain ⟨e, he, hx⟩ := h
  exact card_pos.mpr ⟨e, D.mem_colorPairs.mpr ⟨he, hx⟩⟩

theorem Large.no_meet (hi : D.Large a i x) (hj : D.Large a j y) (hxy : x ≠ y) :
    j ∉ D.neighbors a i := by
  intro hh
  obtain ⟨e, he, _, hj'⟩ := D.mem_neighbors.mp hh
  have hf := D.mem_live.mpr ⟨D.mem_line.mp hj', (D.mem_live.mp he).2⟩
  exact hxy ((hi.mono he).symm.trans (hj.mono hf))

theorem Large.ne (hi : D.Large a i x) (hj : D.Large a j y) (hxy : x ≠ y) :
    i ≠ j := by
  rintro rfl
  exact hxy (hi.unique hj)

theorem Solution.large_other_unique (ha : D.Solution a)
    (hi : D.Large a i x) (hj : D.Large a j y) (hk : D.Large a k z)
    (hxy : x ≠ y) (hxz : x ≠ z) : j = k :=
  ha.missed_unique (i := i) (by rw [hi.2.1])
    (hi.ne hj hxy).symm (hi.ne hk hxz).symm (hi.no_meet hj hxy) (hi.no_meet hk hxz)

theorem Solution.not_three_large (ha : D.Solution a) (hp : Palette x y z)
    (hx : D.HasLarge a x) (hy : D.HasLarge a y) (hz : D.HasLarge a z) : False := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  exact (hj.ne hk hp.yz) (ha.large_other_unique hi hj hk hp.xy hp.xz)

theorem Solution.large_ends (ha : D.Solution a) (hi : D.Large a i x) :
    9 ≤ (D.ends a i x).card := by
  have he : D.colorPairs a i x = D.pairs a i := by
    ext e
    rw [D.mem_colorPairs]
    exact ⟨And.left, fun he => ⟨he, hi.pair he⟩⟩
  rw [D.end_card, he]
  have h := ha.nearly_max (i := i) (by rw [hi.2.1])
  rw [hi.2.1] at h
  omega

theorem Solution.end_pressure (ha : D.Solution a) (h : j ∈ D.ends a i x) :
    32 ≤ D.pressure a i x + D.pressure a j x := by
  obtain ⟨e, he, rfl, hij, hl⟩ := D.mem_ends.mp h
  exact ha.pressure_pair he hij hl

theorem Solution.ends_eleven (ha : D.Solution a) (hi : D.valence a i = 11) (x : Bits) :
    (D.ends a i x).card = D.count a i x := by
  rw [D.end_card]
  unfold count
  congr 1
  ext e
  simp only [D.mem_colorPairs, mem_filter, D.mem_pairs]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨he, hx⟩
    obtain ⟨hi', he'⟩ := D.mem_live.mp he
    have := ha.line_valence he' (D.mem_line.mpr hi')
    have := ha.line_size he'
    exact ⟨⟨he, by omega⟩, hx⟩

theorem Solution.count_eleven (ha : D.Solution a) (hi : D.valence a i = 11) (hx : x ≠ 0) :
    1 ≤ D.count a i x ∧ D.count a i x ≤ 5 ∧ D.count a i x % 2 = 1 := by
  obtain ⟨ht, hc, he, hm, hs⟩ := ha.pressure_data hx i
  omega

theorem Solution.end_large (ha : D.Solution a) (hi : D.valence a i = 11)
    (hc : D.count a i x < 5) (hj : j ∈ D.ends a i x) : D.Large a j x := by
  have hh := ha.end_pressure hj
  rw [pressure, hi] at hh
  exact ha.pressure_large (D.end_label hj).nonzero (by omega)

theorem Solution.small_has_large (ha : D.Solution a) (hi : D.valence a i = 11)
    (hx : x ≠ 0) (hc : D.count a i x < 5) : D.HasLarge a x := by
  have he : 0 < (D.ends a i x).card := by
    rw [ha.ends_eleven hi]
    exact (ha.count_eleven hi hx).1
  obtain ⟨j, hj⟩ := card_pos.mp he
  exact ⟨j, ha.end_large hi hc hj⟩

theorem Solution.two_small (ha : D.Solution a) (hi : D.valence a i = 11)
    (hxy : x ≠ y) (hy : y ≠ 0) (hx' : D.count a i x < 5) (hy' : D.count a i y < 5) :
    D.count a i x ≤ 1 := by
  obtain ⟨j, hj⟩ := ha.small_has_large hi hy hy'
  rw [← ha.ends_eleven hi, card_le_one]
  intro p hp q hq
  exact ha.large_other_unique hj (ha.end_large hi hx' hp) (ha.end_large hi hx' hq)
    hxy.symm hxy.symm

theorem Solution.eleven_one_or_five (ha : D.Solution a)
    (hi : D.valence a i = 11) (hx : x ≠ 0) :
    D.count a i x = 1 ∨ D.count a i x = 5 := by
  obtain ⟨y, z, hp⟩ := Palette.exists_of hx
  have hv := ha.count_eleven hi hx
  have hs := D.counts_sum hp a i
  by_contra! h
  have hc : D.count a i x = 3 := by omega
  by_cases hy : D.count a i y < 5
  · have := ha.two_small hi hp.xy hp.hy (by omega) hy
    omega
  · have := ha.two_small hi hp.xz hp.hz (by omega) (by omega)
    omega

end Diagram
end
end TorsionRealization.Small
