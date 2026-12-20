import SmallLarge

/-!
# Two binary coordinates cannot have valence eleven

The only remaining multiplicity pattern at eleven is `(1,5,5)`. A
large point of the singleton label has a pair neighborhood intersecting
each of the five-element neighborhoods. Equality in (14) forces a large
point in each of the other two labels as well, a contradiction.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {D : Diagram 12 P V B}
  {a : V → Bits} {i j : P} {x y z : Bits}

theorem Solution.pressure_second (ha : D.Solution a)
    (hw : 16 ≤ D.pressure a i x) (hx : x ≠ 0)
    (hy : D.PairLabel a i y) (hyx : y ≠ x) :
    D.valence a i = 11 ∧ D.count a i x = 5 := by
  obtain ⟨e, he, he'⟩ := hy
  exact (ha.pressure_class hx hw).resolve_left fun h =>
    hyx (he'.symm.trans (h.2.2 e he))

theorem Solution.eleven_palette (ha : D.Solution a) (hi : D.valence a i = 11) :
    ∃ x y z, Palette x y z ∧ D.count a i x = 1 ∧ D.count a i y = 5 ∧ D.count a i z = 5 := by
  let x : Bits := (1, 0)
  obtain ⟨y, z, hp⟩ := Palette.exists_of (show x ≠ 0 by decide)
  have hx := ha.eleven_one_or_five hi hp.hx
  have hy := ha.eleven_one_or_five hi hp.hy
  have hz := ha.eleven_one_or_five hi hp.hz
  have hs := D.counts_sum hp a i
  by_cases hx' : D.count a i x = 1
  · exact ⟨x, y, z, hp, hx', by omega, by omega⟩
  by_cases hy' : D.count a i y = 1
  · exact ⟨y, z, x, hp.rotate, hy', by omega, by omega⟩
  · exact ⟨z, x, y, hp.rotate.rotate, by omega, by omega, by omega⟩

theorem Solution.eleven_forces_third (ha : D.Solution a) (hi : D.valence a i = 11)
    (hp : Palette x y z) (hx : D.count a i x = 1) (hy : D.count a i y = 5)
    (hz : D.count a i z = 5) (hl : D.HasLarge a x) : D.HasLarge a z := by
  obtain ⟨j, hj⟩ := hl
  have hcard : (D.ends a i y).card = 5 := (ha.ends_eleven hi _).trans hy
  have hcard' := ha.large_ends hj
  obtain ⟨k, hk, hk'⟩ := intersect_of_sum
    (show Fintype.card P < (D.ends a i y).card + (D.ends a j x).card by rw [D.points]; omega)
  have hwy : D.pressure a i y = 16 := by rw [pressure, hi, hy]
  have hwk : 16 ≤ D.pressure a k y := by have := ha.end_pressure hk; omega
  obtain ⟨hkv, hky⟩ := ha.pressure_second hwk hp.hy (D.end_label (D.end_symm hk')) hp.xy
  have hw : D.pressure a i y + D.pressure a k y = 32 := by rw [hwy, pressure, hkv, hky]
  obtain ⟨e, _, he, hik, he'⟩ := D.mem_ends.mp hk
  have hc := ha.pressure_balance hp.rotate he hik he' hw
  have hs := D.counts_sum hp a k
  exact ha.small_has_large hkv hp.hz (by omega)

/-- The maximum valence for any labeling in two binary coordinates. -/
theorem Solution.bits_bound (ha : D.Solution a) (i : P) : D.valence a i ≤ 10 := by
  by_contra! h
  have hi : D.valence a i = 11 := by have := ha.valence_bound i; omega
  obtain ⟨x, y, z, hp, hx, hy, hz⟩ := ha.eleven_palette hi
  have hl := ha.small_has_large hi hp.hx (by omega)
  exact ha.not_three_large hp hl
    (ha.eleven_forces_third hi hp.swap hx hz hy hl)
    (ha.eleven_forces_third hi hp hx hy hz hl)

theorem Solution.pressure_mono (ha : D.Solution a) (hx : x ≠ 0)
    (hw : 16 ≤ D.pressure a i x) :
    8 ≤ D.valence a i ∧ D.valence a i ≤ 10 ∧ ∀ e ∈ D.pairs a i, a e = x :=
  (ha.pressure_class hx hw).resolve_right fun h => by have := ha.bits_bound i; omega

theorem Solution.pressure_mixed (ha : D.Solution a) (hx : x ≠ 0)
    (hy : D.PairLabel a i y) (hz : D.PairLabel a i z) (hyz : y ≠ z) :
    D.pressure a i x < 16 := by
  by_contra! hh
  obtain ⟨e, he, he'⟩ := hy
  obtain ⟨f, hf, hf'⟩ := hz
  have h := (ha.pressure_mono hx hh).2.2
  exact hyz ((he'.symm.trans (h e he)).trans ((h f hf).symm.trans hf'))

end
end TorsionRealization.Small.Diagram
