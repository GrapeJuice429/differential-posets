import SmallTwoLarge

/-!
# The binary kernel at twelve

For a label without a large point, the endpoints of pairs of that label
form a class of at least six points. Every active pair there has that
same label. Two independent solutions would force two such disjoint
classes, each consisting entirely of pure points of valence eight.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] (D : Diagram 12 P V B)

def colorClass (a : V → Bits) (x : Bits) := univ.filter fun i => D.PairLabel a i x

variable {a : V → Bits} {i j : P} {x y : Bits}

@[simp] theorem mem_colorClass : i ∈ D.colorClass a x ↔ D.PairLabel a i x := by
  simp [colorClass]

theorem ends_class (a : V → Bits) (x : Bits) (i : P) :
    D.ends a i x ⊆ D.colorClass a x :=
  fun _ hj => D.mem_colorClass.mpr (D.end_label (D.end_symm hj))

variable {D}

theorem Solution.class_weight (ha : D.Solution a) (hx : ¬D.HasLarge a x)
    (hi : D.PairLabel a i x) : D.pressure a i x = 16 := by
  obtain ⟨j, hj⟩ := hi.ends_nonempty
  have hle (p : P) : D.pressure a p x ≤ 16 := by
    by_contra! h
    exact hx ⟨p, ha.pressure_large hi.nonzero h⟩
  have := ha.end_pressure hj
  have := hle i
  have := hle j
  omega

theorem Solution.class_label (ha : D.Solution a) (hx : ¬D.HasLarge a x)
    (hi : D.PairLabel a i x) (hy : D.PairLabel a i y) : y = x := by
  obtain ⟨e, he, he'⟩ := hy
  exact he'.symm.trans ((ha.pressure_mono hi.nonzero (ha.class_weight hx hi).ge).2.2 e he)

theorem Solution.class_bound (ha : D.Solution a) (hx : ¬D.HasLarge a x)
    (hi : D.PairLabel a i x) :
    8 ≤ D.valence a i ∧ D.valence a i * 2 ≤ 10 + (D.colorClass a x).card := by
  have hh := ha.pressure_mono hi.nonzero (ha.class_weight hx hi).ge
  have he : D.colorPairs a i x = D.pairs a i := by
    ext e
    rw [D.mem_colorPairs]
    exact ⟨And.left, fun he => ⟨he, hh.2.2 e he⟩⟩
  have hs : insert i (D.ends a i x) ⊆ D.colorClass a x :=
    insert_subset (D.mem_colorClass.mpr hi) (D.ends_class a x i)
  have hle := card_le_card hs
  rw [card_insert_of_notMem (show i ∉ D.ends a i x from D.self_notMem_others i _),
    D.end_card, he] at hle
  have hp : D.valence a i * 2 ≤ 12 - 1 + (D.pairs a i).card := ha.pairs_bound i
  exact ⟨hh.1, by omega⟩

theorem Solution.class_lower (ha : D.Solution a) (hx : ¬D.HasLarge a x)
    (hi : D.PairLabel a i x) : 6 ≤ (D.colorClass a x).card := by
  have := ha.class_bound hx hi
  omega

theorem Solution.class_six (ha : D.Solution a) (hx : ¬D.HasLarge a x)
    (hi : D.PairLabel a i x) (hs : (D.colorClass a x).card = 6) :
    D.valence a i = 8 ∧ ∀ e ∈ D.live a i, a e = x := by
  have := ha.class_bound hx hi
  have hw := ha.class_weight hx hi
  unfold pressure at hw
  exact ⟨by omega, (D.count_eq_iff _ _ _).mp (by omega)⟩

theorem Solution.project_pair_label (ha : D.Solution a) (hx : x ≠ 0)
    (hn : project x a ≠ 0) : ∃ y i, y ≠ x ∧ D.PairLabel a i y := by
  obtain ⟨e, he, hk⟩ := (ha.projected x).binary_pair (by decide) hn
  obtain ⟨i, hi⟩ := D.line_nonempty e
  obtain ⟨he', hyx⟩ := (det2_nonzero _ _ hx).mp he
  exact ⟨a e, i, hyx, e, D.mem_pairs.mpr ⟨D.mem_live.mpr ⟨D.mem_line.mp hi, he'⟩, hk⟩, rfl⟩

theorem Solution.independent_no_large (ha : D.Solution a)
    (hind : ∀ x : Bits, x ≠ 0 → project x a ≠ 0) (x : Bits) : ¬D.HasLarge a x := by
  rintro ⟨i, hi⟩
  obtain ⟨y, j, hyx, hj⟩ := ha.project_pair_label hi.1 (hind x hi.1)
  have hy : ¬D.HasLarge a y := by
    rintro ⟨k, hk⟩
    exact hyx (ha.large_one_label hk hi)
  have := ha.class_lower hy hj
  have := ha.large_ends hi
  obtain ⟨k, hk, hk'⟩ := intersect_of_sum
    (show Fintype.card P < (D.ends a i x).card + (D.colorClass a y).card by rw [D.points]; omega)
  exact hyx (ha.class_label hy (D.mem_colorClass.mp hk') (D.end_label (D.end_symm hk))).symm

theorem Solution.binary_dependent (ha : D.Solution a)
    (hind : ∀ x : Bits, x ≠ 0 → project x a ≠ 0) : False := by
  have hlarge := ha.independent_no_large hind
  obtain ⟨x, i, _, hi⟩ := ha.project_pair_label (x := (1, 0)) (by decide) (hind _ (by decide))
  obtain ⟨y, j, hyx, hj⟩ := ha.project_pair_label hi.nonzero (hind _ hi.nonzero)
  have hx := ha.class_lower (hlarge x) hi
  have hy := ha.class_lower (hlarge y) hj
  have hd : Disjoint (D.colorClass a x) (D.colorClass a y) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact hyx (ha.class_label (hlarge x) (D.mem_colorClass.mp hp) (D.mem_colorClass.mp hp'))
  have hcard := card_union_of_disjoint hd
  have hle := card_le_univ (D.colorClass a x ∪ D.colorClass a y)
  rw [D.points] at hle
  have he : D.colorClass a x ∪ D.colorClass a y = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, D.points]; omega)
  obtain ⟨hv, hm⟩ := ha.class_six (hlarge x) hi (by omega)
  have hs : D.neighbors a i ⊆ D.colorClass a x := by
    intro k hk
    have hu : k ∈ D.colorClass a x ∪ D.colorClass a y := by rw [he]; simp
    apply (mem_union.mp hu).resolve_right
    intro hky
    obtain ⟨_, hm'⟩ := ha.class_six (hlarge y) (D.mem_colorClass.mp hky) (by omega)
    obtain ⟨e, he', _, hk'⟩ := D.mem_neighbors.mp hk
    have hke := D.mem_live.mpr ⟨D.mem_line.mp hk', (D.mem_live.mp he').2⟩
    exact hyx ((hm' e hke).symm.trans (hm e he'))
  have := (ha.neighbors_lower i).trans (card_le_card hs)
  omega

theorem Solution.binary_twelve_unique {a b : V → ZMod 2}
    (ha : D.Solution a) (hb : D.Solution b) (hna : a ≠ 0) (hnb : b ≠ 0) : a = b := by
  by_contra h
  exact (ha.prod hb).binary_dependent (fun _ hx => det2_independent hna hnb h hx)

end
end TorsionRealization.Small.Diagram
