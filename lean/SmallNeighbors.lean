import SmallPairs

/-!
# Counting neighboring points and projected labels

Every active line through a point supplies a distinct other point.
A set of nonpairs through that point consumes one extra point per
line. These two estimates also apply to the support of a homomorphic
image of the labels.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A A' : Type*} [AddCommGroup A] [AddCommGroup A'] (D : Diagram r P V B)

/-- Points incident to some active line through `i`, excluding `i`. -/
def neighbors (a : V → A) (i : P) := D.others i (D.live a i)

variable {a : V → A} {i j k : P} {e : V}

@[simp] theorem mem_neighbors :
    j ∈ D.neighbors a i ↔ ∃ e ∈ D.live a i, j ≠ i ∧ j ∈ D.line e := D.mem_others

@[simp] theorem self_notMem_neighbors (a : V → A) (i : P) : i ∉ D.neighbors a i :=
  D.self_notMem_others _ _

theorem neighbor_symm (h : j ∈ D.neighbors a i) : i ∈ D.neighbors a j := by
  obtain ⟨e, he, hji, hj⟩ := D.mem_neighbors.mp h
  obtain ⟨hi, he'⟩ := D.mem_live.mp he
  exact D.mem_neighbors.mpr ⟨e, D.mem_live.mpr ⟨D.mem_line.mp hj, he'⟩, hji.symm,
    D.mem_line.mpr hi⟩

theorem neighbor_used (h : j ∈ D.neighbors a i) : 0 < D.valence a j := by
  obtain ⟨e, he, _, hj⟩ := D.mem_neighbors.mp h
  exact D.live_pos (D.mem_live.mp he).2 hj

theorem map_live (f : A →+ A') (a : V → A) (i : P) :
    D.live (fun e => f (a e)) i ⊆ D.live a i := by
  intro e he
  obtain ⟨hi, he'⟩ := D.mem_live.mp he
  exact D.mem_live.mpr ⟨hi, fun hz => he' (by rw [hz, map_zero])⟩

theorem count_le (a : V → A) (i : P) (x : A) : D.count a i x ≤ D.valence a i :=
  card_filter_le _ _

theorem count_eq_iff (a : V → A) (i : P) (x : A) :
    D.count a i x = D.valence a i ↔ ∀ e ∈ D.live a i, a e = x := by
  change ((D.live a i).filter fun e => a e = x).card = (D.live a i).card ↔ _
  rw [card_filter_eq_iff]

theorem valence_zero (a : V → A) (i : P) :
    D.valence a i = 0 ↔ ∀ e ∈ D.star i, a e = 0 := by
  rw [valence, card_eq_zero, eq_empty_iff_forall_notMem]
  simp

variable {D}

theorem Solution.neighbors_lower (ha : D.Solution a) (i : P) :
    D.valence a i ≤ (D.neighbors a i).card := by
  rw [neighbors, D.others_card (show D.live a i ⊆ D.star i from filter_subset _ _), valence, card_eq_sum_ones (D.live a i)]
  exact sum_le_sum fun _ he => Nat.le_sub_one_of_lt (ha.line_size (D.mem_live.mp he).2)

theorem Solution.misses_at_most_one (ha : D.Solution a) (hi : r ≤ D.valence a i + 2) :
    (insert i (D.neighbors a i))ᶜ.card ≤ 1 := by
  have h := ha.neighbors_lower i
  rw [card_compl, card_insert_of_notMem (D.self_notMem_neighbors _ _), D.points]
  omega

theorem Solution.missed_unique (ha : D.Solution a) (hi : r ≤ D.valence a i + 2)
    (hji : j ≠ i) (hki : k ≠ i) (hj : j ∉ D.neighbors a i) (hk : k ∉ D.neighbors a i) :
    j = k :=
  card_le_one.mp (ha.misses_at_most_one hi)
    j (mem_compl.mpr (by rw [mem_insert]; exact not_or.mpr ⟨hji, hj⟩))
    k (mem_compl.mpr (by rw [mem_insert]; exact not_or.mpr ⟨hki, hk⟩))

theorem Solution.high_zero_unique (ha : D.Solution a) (h : 0 < D.valence a i)
    (hi : r ≤ D.valence a i + 2) (hj : D.valence a j = 0) (hk : D.valence a k = 0) :
    j = k := by
  apply ha.missed_unique hi
  · rintro rfl; omega
  · rintro rfl; omega
  · exact fun hh => (D.neighbor_used hh).ne' hj
  · exact fun hh => (D.neighbor_used hh).ne' hk

theorem Solution.nonpair_budget (ha : D.Solution a) {S : Finset V}
    (hs : S ⊆ D.live a i) (hk : ∀ e ∈ S, (D.line e).card ≠ 2) :
    D.valence a i + S.card ≤ r - 1 := by
  apply le_trans _ (ha.valence_budget i)
  apply Nat.add_le_add_left
  rw [card_eq_sum_ones]
  apply le_trans _ (sum_le_sum_of_subset hs)
  apply sum_le_sum
  intro e he
  have := ha.line_size (D.mem_live.mp (hs he)).2
  have := hk e he
  omega

theorem Solution.endpoint (ha : D.Solution a) (he : a e ≠ 0) (hi : i ∈ D.line e)
    (hk : (D.line e).card = 2) : 5 ≤ D.valence a i := by
  obtain ⟨j, hij, hl⟩ := D.pair_end hi hk
  have := ha.pair_lower he hij hl
  have := ha.valence_bound j
  have := D.positive
  omega

theorem Solution.binary_endpoint {a : V → ZMod 2} (ha : D.Solution a) (he : a e ≠ 0)
    (hi : i ∈ D.line e) (hk : (D.line e).card = 2) : 6 ≤ D.valence a i := by
  have := ha.endpoint he hi hk
  have := Nat.even_iff.mp (ha.binary_even i)
  omega

theorem Solution.binary_twelve_high {D : Diagram 12 P V B} {a : V → ZMod 2}
    (ha : D.Solution a) (hn : a ≠ 0) : ∃ i, 8 ≤ D.valence a i ∧ 5 ≤ (D.pairs a i).card := by
  obtain ⟨e, he, hk⟩ := ha.binary_pair (by decide) hn
  obtain ⟨i, j, hij, hl⟩ := card_eq_two.mp hk
  have hh := ha.pair_lower he hij hl
  have h (k : P) (hv : 8 ≤ D.valence a k) : 5 ≤ (D.pairs a k).card := by
    have hp : D.valence a k * 2 ≤ 12 - 1 + (D.pairs a k).card := ha.pairs_bound k
    omega
  by_cases hi : 8 ≤ D.valence a i
  · exact ⟨i, hi, h i hi⟩
  · exact ⟨j, by omega, h j (by omega)⟩

end
end TorsionRealization.Small.Diagram
