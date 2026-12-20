import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card

/-!
# The corners of a Young diagram

The removable boxes are indexed by strict drops in the sequence of row
lengths. The possible additions are the next rows after these drops and
the first row. All indices are zero-based.
-/

namespace Critical.Young
open YoungDiagram

variable {μ ν : YoungDiagram} {i j : ℕ}

def removable (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.colLen 0)).filter fun i => μ.rowLen (i+1) < μ.rowLen i

def addable (μ : YoungDiagram) : Finset ℕ :=
  insert 0 ((removable μ).image Nat.succ)

theorem mem_removable : i ∈ removable μ ↔ μ.rowLen (i+1) < μ.rowLen i := by
  rw [removable, Finset.mem_filter, Finset.mem_range]
  exact and_iff_right_of_imp fun h =>
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.zero_lt_of_lt h))

@[simp] theorem zero_addable (μ : YoungDiagram) : 0 ∈ addable μ := Finset.mem_insert_self _ _

theorem succ_addable : i + 1 ∈ addable μ ↔ μ.rowLen (i+1) < μ.rowLen i := by
  simp [addable, mem_removable]

theorem addable_card (μ : YoungDiagram) :
    (addable μ).card = (removable μ).card + 1 := by
  rw [addable, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Nat.succ_injective]

theorem rlen_bound (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.cells.card := by
  rw [rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem clen_bound (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.cells.card := by
  rw [colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem end_missing (μ : YoungDiagram) (i : ℕ) : (i, μ.rowLen i) ∉ μ.cells :=
  fun h => lt_irrefl _ (mem_iff_lt_rowLen.mp h)

theorem last_present (h : i ∈ removable μ) : (i, μ.rowLen i - 1) ∈ μ.cells :=
  mem_iff_lt_rowLen.mpr (by have := mem_removable.mp h; omega)

/-- Add the outside corner in row `i`. -/
def addBox (μ : YoungDiagram) (i : ℕ) (h : i ∈ addable μ) : YoungDiagram where
  cells := insert (i, μ.rowLen i) μ.cells
  isLowerSet := by
    rintro ⟨x,y⟩ ⟨a,b⟩ ⟨hax,hby⟩ hxy
    change a ≤ x at hax
    change b ≤ y at hby
    rcases Finset.mem_insert.mp hxy with he|hm
    · obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      subst x y
      apply Finset.mem_insert.mpr
      rcases eq_or_lt_of_le hax with rfl|ha
      · rcases eq_or_lt_of_le hby with rfl|hb
        · exact Or.inl rfl
        · exact Or.inr (mem_iff_lt_rowLen.mpr hb)
      · right
        cases i with
        | zero => omega
        | succ i =>
          exact mem_iff_lt_rowLen.mpr (lt_of_le_of_lt hby
            (lt_of_lt_of_le (succ_addable.mp h) (μ.rowLen_anti a i (by omega))))
    · exact Finset.mem_insert_of_mem (μ.up_left_mem hax hby hm)

/-- Remove the inside corner in row `i`. -/
def removeBox (μ : YoungDiagram) (i : ℕ) (h : i ∈ removable μ) : YoungDiagram where
  cells := μ.cells.erase (i, μ.rowLen i - 1)
  isLowerSet := by
    rintro ⟨x,y⟩ ⟨a,b⟩ ⟨hax,hby⟩ hxy
    change a ≤ x at hax
    change b ≤ y at hby
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hxy
    refine Finset.mem_erase.mpr ⟨?_, μ.up_left_mem hax hby hm⟩
    intro he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    subst a b
    have hy := mem_iff_lt_rowLen.mp hm
    rcases eq_or_lt_of_le hax with rfl|ha
    · exact hne (Prod.ext rfl (show y = _ from by omega))
    · have := μ.rowLen_anti (i+1) x ha
      have := mem_removable.mp h
      omega

@[simp] theorem addBox_size (h : i ∈ addable μ) :
    (addBox μ i h).cells.card = μ.cells.card + 1 :=
  Finset.card_insert_of_notMem (end_missing μ i)

@[simp] theorem removeBox_size (h : i ∈ removable μ) :
    (removeBox μ i h).cells.card + 1 = μ.cells.card :=
  Finset.card_erase_add_one (last_present h)

theorem le_addBox (h : i ∈ addable μ) : μ ≤ addBox μ i h :=
  cells_subset_iff.mp (Finset.subset_insert _ _)

theorem removeBox_le (h : i ∈ removable μ) : removeBox μ i h ≤ μ :=
  cells_subset_iff.mp (Finset.erase_subset _ _)

theorem addBox_inj {hi : i ∈ addable μ} {hj : j ∈ addable μ}
    (e : addBox μ i hi = addBox μ j hj) : i = j := by
  have hm : (i, μ.rowLen i) ∈ (addBox μ i hi).cells := Finset.mem_insert_self _ _
  rw [e] at hm
  exact congrArg Prod.fst ((Finset.mem_insert.mp hm).resolve_right (end_missing μ i))

theorem removeBox_inj {hi : i ∈ removable μ} {hj : j ∈ removable μ}
    (e : removeBox μ i hi = removeBox μ j hj) : i = j := by
  have hm : (i, μ.rowLen i - 1) ∉ (removeBox μ i hi).cells := Finset.notMem_erase _ _
  rw [e] at hm
  by_contra hn
  exact hm (Finset.mem_erase.mpr ⟨fun he => hn (congrArg Prod.fst he), last_present hi⟩)

theorem missing_cell (hle : μ ≤ ν) (hc : ν.cells.card = μ.cells.card + 1) :
    ∃ i j, (i,j) ∉ μ.cells ∧ ν.cells = insert (i,j) μ.cells := by
  have hd : (ν.cells \ μ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset (cells_subset_iff.mpr hle), hc]; omega
  obtain ⟨⟨i,j⟩,hij⟩ := Finset.card_eq_one.mp hd
  refine ⟨i,j,(Finset.mem_sdiff.mp (show (i,j) ∈ ν.cells \ μ.cells from by simp [hij])).2, ?_⟩
  have h := Finset.sdiff_union_of_subset (cells_subset_iff.mpr hle)
  rw [hij, Finset.singleton_union] at h
  exact h.symm

theorem corner_of_edge (hle : μ ≤ ν) (hc : ν.cells.card = μ.cells.card + 1) :
    ∃ i, ∃ (ha : i ∈ addable μ) (hr : i ∈ removable ν),
      addBox μ i ha = ν ∧ removeBox ν i hr = μ := by
  obtain ⟨i,j,hj,he⟩ := missing_cell hle hc
  have hm : (i,j) ∈ ν.cells := by rw [he]; exact Finset.mem_insert_self _ _
  have inj {a b : ℕ} (hab : (a,b) ∈ ν) (hne : (a,b) ≠ (i,j)) : (a,b) ∈ μ := by
    have h : (a,b) ∈ ν.cells := hab
    rw [he] at h
    exact (Finset.mem_insert.mp h).resolve_left hne
  have hjμ : μ.rowLen i = j := by
    have hle' : μ.rowLen i ≤ j := le_of_not_gt fun h => hj (mem_iff_lt_rowLen.mpr h)
    exact le_antisymm hle' (le_of_not_gt fun h =>
      end_missing μ i (inj (ν.up_left_mem le_rfl h.le hm) (fun e => h.ne (congrArg Prod.snd e))))
  have hjν : ν.rowLen i = j + 1 := by
    have := mem_iff_lt_rowLen.mp hm
    apply Nat.le_antisymm _ this
    by_contra! h
    exact hj (μ.up_left_mem le_rfl (Nat.le_succ j)
      (inj (mem_iff_lt_rowLen.mpr h) (by simp)))
  have hr : i ∈ removable ν := by
    refine mem_removable.mpr ?_
    rw [hjν]
    apply Nat.lt_succ_iff.mpr
    exact le_of_not_gt fun h =>
      hj (μ.up_left_mem (Nat.le_succ i) le_rfl (inj (mem_iff_lt_rowLen.mpr h) (by simp)))
  have ha : i ∈ addable μ := by
    cases i with
    | zero => exact zero_addable _
    | succ i =>
      rw [succ_addable, hjμ]
      exact mem_iff_lt_rowLen.mp (inj (ν.up_left_mem (Nat.le_succ i) le_rfl hm) (by simp))
  refine ⟨i,ha,hr,YoungDiagram.ext ?_,YoungDiagram.ext ?_⟩
  · change insert (i,μ.rowLen i) μ.cells = _
    rw [hjμ, he]
  · change ν.cells.erase (i, ν.rowLen i - 1) = _
    rw [hjν, Nat.add_sub_cancel, he, Finset.erase_insert hj]

end Critical.Young
