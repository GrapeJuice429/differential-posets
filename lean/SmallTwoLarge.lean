import SmallNoEleven

/-!
# Large points have a common binary label

Two large points of different labels would have a common pair neighbor.
At this neighbor each of the three projections has a pair, forcing
valence at least nine. All its pairs would then have to end at large
points, although only the two given large points could occur.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {D : Diagram 12 P V B}
  {a : V → Bits} {i j k : P} {x y z : Bits}

theorem Solution.pair_projection (ha : D.Solution a) (hx : D.PairLabel a i x)
    (hz : z ≠ 0) (hxz : x ≠ z) : 6 ≤ D.valence (project z a) i := by
  obtain ⟨e, he, rfl⟩ := hx
  obtain ⟨he', hk⟩ := D.mem_pairs.mp he
  obtain ⟨hi, hn⟩ := D.mem_live.mp he'
  have hp : project z a e ≠ 0 := (det2_nonzero z (a e) hz).mpr ⟨hn, hxz⟩
  exact (ha.projected z).binary_endpoint hp (D.mem_line.mpr hi) hk

theorem Solution.two_pairs_valence (ha : D.Solution a) (hx : D.PairLabel a i x)
    (hy : D.PairLabel a i y) (hxy : x ≠ y) : 9 ≤ D.valence a i := by
  have hp := Palette.third hx.nonzero hy.nonzero hxy
  have hs := D.counts_sum hp a i
  have := D.project_valence2 hp.hx a i
  have := D.project_valence2 hp.hy a i
  have := D.project_valence2 hp.hz a i
  have := ha.pair_projection hx hp.hy hp.xy
  have := ha.pair_projection hy hp.hx hp.xy.symm
  have := ha.pair_projection hx hp.hz hp.xz
  omega

theorem Solution.mixed_end_large (ha : D.Solution a) (hx : D.PairLabel a i x)
    (hy : D.PairLabel a i y) (hxy : x ≠ y) (hj : j ∈ D.others i (D.pairs a i)) :
    ∃ z, D.Large a j z := by
  obtain ⟨e, he, hji, hj'⟩ := D.mem_others.mp hj
  have hh := D.mem_others.mpr
    ⟨e, D.mem_colorPairs.mpr ⟨he, rfl⟩, hji, hj'⟩
  have hh' : j ∈ D.ends a i (a e) := hh
  have hn := (D.end_label hh').nonzero
  have := ha.end_pressure hh'
  have := ha.pressure_mixed hn hx hy hxy
  exact ⟨a e, ha.pressure_large hn (by omega)⟩

theorem Solution.large_one_label (ha : D.Solution a) (hi : D.Large a i x)
    (hj : D.Large a j y) : x = y := by
  by_contra hxy
  have hcard := ha.large_ends hi
  have hcard' := ha.large_ends hj
  obtain ⟨k, hk, hk'⟩ := intersect_of_sum
    (show Fintype.card P < (D.ends a i x).card + (D.ends a j y).card by rw [D.points]; omega)
  have hx := D.end_label (D.end_symm hk)
  have hy := D.end_label (D.end_symm hk')
  have hs : D.others k (D.pairs a k) ⊆ {i, j} := by
    intro p hp
    obtain ⟨z, hz⟩ := ha.mixed_end_large hx hy hxy hp
    rw [mem_insert, mem_singleton]
    by_cases hxz : x = z
    · subst z
      exact Or.inl (ha.large_other_unique hj hz hi (Ne.symm hxy) (Ne.symm hxy))
    · exact Or.inr (ha.large_other_unique hi hz hj hxz hxy)
  have hle := card_le_card hs
  rw [D.others_pairs_card, card_pair (hi.ne hj hxy)] at hle
  have ht := ha.two_pairs_valence hx hy hxy
  have hp : D.valence a k * 2 ≤ 12 - 1 + (D.pairs a k).card := ha.pairs_bound k
  omega

end
end TorsionRealization.Small.Diagram
