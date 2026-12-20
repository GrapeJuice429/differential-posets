import BinaryTheorem

/-!
# Both marked binary planes at parameter twelve

The first six points are high, paired consecutively. The last six
are low, in cyclic order. Points 6,7,8 are associated to the three
matched pairs, respectively.
-/
namespace TorsionRealization.TwelveBinary
open Binary Differential Finset
noncomputable section

abbrev Point := Fin 12

def active (p q : Point) : Bool :=
  if p.val < 6 then
    if q.val < 6 then decide (p.val / 2 ≠ q.val / 2) else true
  else
    if q.val < 6 then true
    else decide ((p.val + 1) % 6 = q.val % 6 ∨ (q.val + 1) % 6 = p.val % 6)

def reduced (p q : Point) : Bool :=
  if p.val < 6 then
    if q.val < 6 then active p q
    else decide (9 ≤ q.val ∨ q.val - 6 = p.val / 2)
  else decide (p.val < 9 ∧ q.val < 6 ∧ p.val - 6 ≠ q.val / 2)

def slots (p : Point) := univ.filter fun q => active p q
def marks (p : Point) := univ.filter fun q => reduced p q
def cost (p : Point) := if p.val < 6 then 56 else if p.val < 9 then 48 else 52

@[simp] lemma mem_slots {p q : Point} : q ∈ slots p ↔ active p q := by simp [slots]
@[simp] lemma mem_marks {p q : Point} : q ∈ marks p ↔ reduced p q := by simp [marks]

lemma sizes : ∀ p, (slots p).card = if p.val < 6 then 10 else 8 := by decide

lemma mark_sizes : ∀ p, (marks p).card = if p.val < 6 then 8 else if p.val < 9 then 4 else 0 := by
  decide

lemma build (p : Point) : Template 12 (slots p).card (marks p).card (cost p) := by
  rw [sizes,mark_sizes,cost]
  by_cases h : p.val < 6
  · simp only [if_pos h]
    exact Template.high
  rw [if_neg h, if_neg h, if_neg h]
  by_cases s : p.val < 9
  · simp only [if_pos s]
    exact Template.low
  simp only [if_neg s]
  exact Template.regular (s := 8) (by decide) (by decide) (by decide) (by decide)

lemma reciprocal {p q} (h : q ∈ slots p) : p ∈ slots q :=
  mem_slots.mpr ((by decide : ∀ p q, active p q → active q p) _ _ (mem_slots.mp h))

lemma balance : Balanced 12 slots marks := by
  apply balanced_symmetric (fun _ _ e => reciprocal e)
  · simp only [sizes,mem_slots,mem_marks]
    decide
  · intro p
    rw [sizes]
    split <;> decide

lemma connected {G : Type} (a : Point → G) (step : ∀ p q, q ∈ slots p → a p = a q)
    (p q : Point) : a p = a q := by
  have common (i : Point) : a i = a 0 := by
    by_cases h : i.val < 6
    · have k := (by decide : ∀ i : Point, i.val < 6 → active i 6) i h
      exact (step i 6 (mem_slots.mpr k)).trans (step 6 0 (mem_slots.mpr (by decide)))
    exact step i 0 (mem_slots.mpr ((by decide : ∀ i : Point, ¬i.val < 6 → active i 0) i h))
  exact (common p).trans (common q).symm

def plan : Plan 12 Point where
  positive := by decide
  points := Fintype.card_fin _
  slots := slots
  marks := marks
  save := cost
  live := univ
  noLoop := by simp only [mem_slots]; decide
  inside := by
    intro p q h
    exact mem_slots.mpr ((by decide : ∀ p q, reduced p q → active p q) p q (mem_marks.mp h))
  build := build
  balance := balance
  supported i _ := card_pos.mp (by rw [sizes]; split <;> decide)
  reciprocal _ _ _ h := ⟨mem_univ _,reciprocal h⟩
  deficient := by simp
  connected := by
    intro G a step p _ q _
    exact connected a (fun i j => step i (mem_univ _) j) p q

abbrev ranks := edgeRanks 12 636

theorem realize : Realizes 12 ranks 54 := by
  refine plan.realize ⟨0,mem_univ _⟩ ?_ ?_
  · change (∑ i : Point, cost i) = 636
    decide
  · change (∑ i : Point, (slots i).card) = _
    simp_rw [sizes]
    decide

theorem ranks_eq : ranks 0 = 1 ∧ ranks 1 = 12 ∧ ranks 2 = 90 ∧ ranks 3 = 600 := by
  norm_num [ranks,edgeRanks,reflected]

theorem second_plane :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary 12 ranks X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 2 (by decide) 1)) := by
  obtain ⟨X,po,o,e,hw⟩ := realize
  exact ⟨X,po,o,⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    (ordinary_prefix o).binary_marked_plane e 1 (by rw [hw]; decide)⟩

theorem first_plane :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary 12 (regularRanks 12 4) X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 2 (by decide) 0)) := by
  have h : Realizes 12 (regularRanks 12 4) 48 := regular_split (by decide) (by decide)
  obtain ⟨X,po,o,e,hw⟩ := h
  exact ⟨X,po,o,⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    (ordinary_prefix o).binary_hyperbolic e (by rw [hw]; decide)⟩

end
end TorsionRealization.TwelveBinary
