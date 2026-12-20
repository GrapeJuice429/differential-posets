import SmallDirections

/-!
# Label multiplicities for two binary coordinates at twelve

The quantity `pressure a i x` is the weight `wᵢ(x)` of (14). If it
exceeds sixteen then all ten active lines at the point have label `x`.
At equality, any second pair label forces maximal valence eleven.
-/

namespace TorsionRealization.Small
noncomputable section
open Finset

abbrev Bits := Vec2 2

theorem bits_neg : ∀ x : Bits, -x = x := by decide

/-- An enumeration of the three nonzero binary directions. -/
structure Palette (x y z : Bits) : Prop where
  hx : x ≠ 0
  hy : y ≠ 0
  hz : z ≠ 0
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

namespace Palette
variable {x y z : Bits}

theorem rotate (h : Palette x y z) : Palette y z x :=
  ⟨h.hy, h.hz, h.hx, h.yz, h.xy.symm, h.xz.symm⟩

theorem swap (h : Palette x y z) : Palette x z y :=
  ⟨h.hx, h.hz, h.hy, h.xz, h.xy, h.yz.symm⟩

theorem exists_of {x : Bits} (hx : x ≠ 0) : ∃ y z, Palette x y z := by
  have h : ∀ x : Bits, x ≠ 0 → ∃ y z : Bits,
      y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by decide
  obtain ⟨y, z, hy, hz, hxy, hxz, hyz⟩ := h _ hx
  exact ⟨y, z, hx, hy, hz, hxy, hxz, hyz⟩

theorem third (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : Palette x y (x + y) := by
  have h : ∀ x y : Bits, x ≠ 0 → y ≠ 0 → x ≠ y →
      x + y ≠ 0 ∧ x ≠ x + y ∧ y ≠ x + y := by decide
  obtain ⟨hz, hxz, hyz⟩ := h _ _ hx hy hxy
  exact ⟨hx, hy, hz, hxy, hxz, hyz⟩

theorem covers (h : Palette x y z) {u : Bits} (hu : u ≠ 0) : u = x ∨ u = y ∨ u = z := by
  have hs : ({0, x, y, z} : Finset Bits).card = 4 := by
    simp [Ne.symm h.hx, Ne.symm h.hy, Ne.symm h.hz, h.xy, h.xz, h.yz]
  have hf : ({0, x, y, z} : Finset Bits) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hs]; decide)
  have hm : u ∈ ({0, x, y, z} : Finset Bits) := hf.symm ▸ mem_univ u
  simpa [hu] using hm

end Palette

namespace Diagram
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] (D : Diagram 12 P V B)

def pressure (a : V → Bits) (i : P) (x : Bits) := D.valence a i + D.count a i x

def Large (a : V → Bits) (i : P) (x : Bits) : Prop :=
  x ≠ 0 ∧ D.valence a i = 10 ∧ D.count a i x = 10

def HasLarge (a : V → Bits) (x : Bits) : Prop := ∃ i, D.Large a i x

def PairLabel (a : V → Bits) (i : P) (x : Bits) : Prop :=
  ∃ e ∈ D.pairs a i, a e = x

def colorPairs (a : V → Bits) (i : P) (x : Bits) := (D.pairs a i).filter fun e => a e = x

def ends (a : V → Bits) (i : P) (x : Bits) := D.others i (D.colorPairs a i x)

variable {a : V → Bits} {i j : P} {x y z : Bits} {e : V}

@[simp] theorem mem_colorPairs :
    e ∈ D.colorPairs a i x ↔ e ∈ D.pairs a i ∧ a e = x := mem_filter

@[simp] theorem mem_ends :
    j ∈ D.ends a i x ↔ ∃ e, a e ≠ 0 ∧ a e = x ∧ i ≠ j ∧ D.line e = {i, j} := by
  rw [ends, D.mem_others]
  constructor
  · rintro ⟨e, he, hji, hj⟩
    obtain ⟨he', hex⟩ := D.mem_colorPairs.mp he
    obtain ⟨hp, hk⟩ := D.mem_pairs.mp he'
    obtain ⟨hi, hn⟩ := D.mem_live.mp hp
    exact ⟨e, hn, hex, hji.symm, D.pair_points (D.mem_line.mpr hi) hj hji.symm hk⟩
  · rintro ⟨e, hn, hex, hij, hl⟩
    have hi : i ∈ D.line e := by rw [hl]; simp
    exact ⟨e, D.mem_colorPairs.mpr ⟨D.mem_pairs.mpr ⟨D.mem_live.mpr ⟨D.mem_line.mp hi, hn⟩,
      by rw [hl, card_pair hij]⟩, hex⟩, hij.symm, by rw [hl]; simp⟩

theorem end_card (a : V → Bits) (i : P) (x : Bits) :
    (D.ends a i x).card = (D.colorPairs a i x).card :=
  D.pair_others_card fun e he => by
    obtain ⟨h, hk⟩ := D.mem_pairs.mp (D.mem_colorPairs.mp he).1
    exact ⟨(D.mem_live.mp h).1, hk⟩

theorem end_symm (h : j ∈ D.ends a i x) : i ∈ D.ends a j x := by
  obtain ⟨e, he, hx, hij, hl⟩ := D.mem_ends.mp h
  exact D.mem_ends.mpr ⟨e, he, hx, hij.symm, hl.trans (pair_comm _ _)⟩

theorem end_label (h : j ∈ D.ends a i x) : D.PairLabel a i x := by
  obtain ⟨e, he, _⟩ := D.mem_others.mp h
  exact ⟨e, D.mem_colorPairs.mp he⟩

theorem counts_sum (h : Palette x y z) (a : V → Bits) (i : P) :
    D.count a i x + D.count a i y + D.count a i z = D.valence a i := by
  unfold count valence
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    card_eq_sum_ones (D.live a i)]
  apply sum_congr rfl
  intro e he
  rcases h.covers (D.mem_live.mp he).2 with he' | he' | he' <;>
    simp [he', h.xy, h.xz, h.yz, h.xy.symm, h.xz.symm, h.yz.symm]

variable {D}

theorem Large.mono (h : D.Large a i x) (he : e ∈ D.live a i) : a e = x :=
  (D.count_eq_iff a i x).mp (h.2.2.trans h.2.1.symm) e he

theorem Large.pair (h : D.Large a i x) (he : e ∈ D.pairs a i) : a e = x :=
  h.mono (D.mem_pairs.mp he).1

theorem Large.unique (h : D.Large a i x) (h' : D.Large a i y) : x = y := by
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < D.valence a i by rw [h.2.1]; decide)
  exact (h.mono he).symm.trans (h'.mono he)

theorem Solution.mono_even (ha : D.Solution a) (hx : x ≠ 0)
    (hs : D.valence (project x a) i = 0) : Even (D.valence a i) := by
  obtain ⟨y, z, hp⟩ := Palette.exists_of hx
  have ht := D.project_valence2 hx a i
  have hy := D.project_valence2 hp.hy a i
  have hc := D.counts_sum hp a i
  rw [show D.valence a i = D.valence (project y a) i by omega]
  exact (ha.projected y).binary_even i

theorem Solution.pressure_data (ha : D.Solution a) (hx : x ≠ 0) (i : P) :
    D.valence a i ≤ 11 ∧ D.count a i x + D.valence (project x a) i = D.valence a i ∧
    D.valence (project x a) i % 2 = 0 ∧
    (D.valence (project x a) i = 0 → D.valence a i % 2 = 0) ∧
    (D.valence (project x a) i < 5 → D.valence a i + D.valence (project x a) i ≤ 11) := by
  refine ⟨ha.valence_bound i, D.project_valence2 hx a i,
    Nat.even_iff.mp ((ha.projected x).binary_even i),
    fun h => Nat.even_iff.mp (ha.mono_even hx h), ?_⟩
  exact fun h => ha.projection_small (det x) h

theorem Solution.pressure_large (ha : D.Solution a) (hx : x ≠ 0)
    (hw : 16 < D.pressure a i x) : D.Large a i x := by
  obtain ⟨ht, hc, he, hm, hs⟩ := ha.pressure_data hx i
  unfold pressure at hw
  exact ⟨hx, by omega, by omega⟩

theorem Solution.pressure_class (ha : D.Solution a) (hx : x ≠ 0)
    (hw : 16 ≤ D.pressure a i x) :
    (8 ≤ D.valence a i ∧ D.valence a i ≤ 10 ∧ ∀ e ∈ D.pairs a i, a e = x) ∨
    (D.valence a i = 11 ∧ D.count a i x = 5) := by
  obtain ⟨ht, hc, he, hm, hs⟩ := ha.pressure_data hx i
  unfold pressure at hw
  by_cases h : D.valence a i = 11
  · exact .inr ⟨h, by omega⟩
  left
  refine ⟨by omega, by omega, ?_⟩
  intro e he'
  obtain ⟨hel, hk⟩ := D.mem_pairs.mp he'
  obtain ⟨hi, hne⟩ := D.mem_live.mp hel
  by_contra hne'
  have he'' : project x a e ≠ 0 := (det2_nonzero _ _ hx).mpr ⟨hne, hne'⟩
  have := (ha.projected x).binary_endpoint he'' (D.mem_line.mpr hi) hk
  omega

theorem Solution.pressure_pair (ha : D.Solution a) (he : a e ≠ 0) (hij : i ≠ j)
    (hl : D.line e = {i, j}) :
    32 ≤ D.pressure a i (a e) + D.pressure a j (a e) := by
  have h := ha.score_lower he
  rw [hl, card_pair hij, sum_pair hij, bits_neg, if_pos rfl, score, score, bits_neg] at h
  exact h

end Diagram
end
end TorsionRealization.Small
