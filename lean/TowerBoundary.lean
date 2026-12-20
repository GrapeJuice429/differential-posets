import TowerGaps

/-! # Single-color gap partitions and the missing root at the boundary -/

noncomputable section
namespace Critical.Young
open YoungDiagram
open scoped Classical

variable {c n m : ℕ}

def flip (A : DiagramsAt c n) : DiagramsAt c n :=
  ⟨fun j => (A.val j).transpose, by simpa [YoungDiagram.transpose] using A.property⟩

@[simp] theorem flip_flip (A : DiagramsAt c n) : flip (flip A) = A :=
  Subtype.ext (funext fun _ => transpose_transpose _)

theorem flip_inj : Function.Injective (flip (c := c) (n := n)) :=
  Function.LeftInverse.injective flip_flip

theorem single_size (A : DiagramsAt 1 n) : (A.val 0).cells.card = n := by
  simpa using A.property

theorem single_nonempty (hn : 0 < n) (A : DiagramsAt 1 n) : (0,0) ∈ A.val 0 := by
  have hp := (single_size A).symm ▸ hn
  obtain ⟨⟨i,j⟩,h⟩ := Finset.card_pos.mp hp
  exact (A.val 0).up_left_mem (Nat.zero_le i) (Nat.zero_le j) h

theorem single_tall (hn : 0 < n) (A : GapShape (0 : Fin 1) n) :
    (1,0) ∈ A.val.val 0 := by
  have h := A.property
  exact mem_iff_lt_rowLen.mpr (lt_of_lt_of_le (mem_iff_lt_rowLen.mp (single_nonempty hn A.val))
    (le_of_not_gt h))

theorem colLen_bump (A : DiagramsAt c n) (j : Fin c) (b : ℕ) (h : b ≠ width A j) :
    ((bump A j).val j).colLen b = (A.val j).colLen b := by
  have he (i : ℕ) : i < ((bump A j).val j).colLen b ↔ i < (A.val j).colLen b := by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen]
    simp only [bump, insertAt, Function.update_self, addBox, mem_mk, Finset.mem_insert,
      Prod.mk.injEq, show b ≠ (A.val j).rowLen 0 from h, and_false, false_or, mem_cells]
  exact le_antisymm (le_of_not_gt fun hl => lt_irrefl _ ((he _).mp hl))
    (le_of_not_gt fun hl => lt_irrefl _ ((he _).mpr hl))

/-- In the transpose this lengthens the longest part by one. -/
def lengthen (hn : 0 < n) (A : GapShape (0 : Fin 1) n) : GapShape (0 : Fin 1) (n+1) := by
  refine ⟨flip (bump (flip A.val) 0), ?_⟩
  have hw : 1 < width (flip A.val) 0 := by
    rw [width, flip, rowLen_transpose]
    exact mem_iff_lt_colLen.mp (single_tall hn A)
  change ¬ ((bump (flip A.val) 0).val 0).transpose.rowLen 1 <
    ((bump (flip A.val) 0).val 0).transpose.rowLen 0
  rw [rowLen_transpose, rowLen_transpose, colLen_bump _ _ 1 hw.ne,
    colLen_bump _ _ 0 (by omega)]
  simp only [flip, colLen_transpose]
  exact A.property

theorem lengthen_inj (hn : 0 < n) : Function.Injective (lengthen hn) :=
  fun _ _ h => Subtype.ext (flip_inj (bump_inj 0 (flip_inj (congrArg Subtype.val h))))

theorem gaps_one_mono (hm : 0 < m) (hmn : m ≤ n) :
    gap (ranks 1) m ≤ gap (ranks 1) n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    refine ih.trans ?_
    rw [gap_count (0 : Fin 1), gap_count (0 : Fin 1)]
    exact Fintype.card_le_of_injective _ (lengthen_inj (hm.trans_le h))

def domino : YoungDiagram where
  cells := {(0,0),(1,0)}
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ ⟨hi,hj⟩ h
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    change a ≤ i at hi
    change b ≤ j at hj
    omega

def gapDomino : GapShape (0 : Fin 1) 2 := by
  refine ⟨⟨fun _ => domino, by simp [domino]⟩, ?_⟩
  intro h
  obtain ⟨b,hb⟩ := (single_iff _ _).mp h
  change domino.colLen b = 1 at hb
  have hm : (0,b) ∈ domino := mem_iff_lt_colLen.mpr (by omega)
  have hzero : b = 0 := by simpa [domino] using hm
  subst b
  have h₁ : 1 < domino.colLen 0 := mem_iff_lt_colLen.mp (by simp [domino])
  omega

@[simp] theorem gap_zero (c : ℕ) : gap (ranks c) 0 = 1 := ranks_zero c

@[simp] theorem gap_one (c : ℕ) : gap (ranks c) 1 = c - 1 := by
  rw [gap_at_succ, ranks_one, ranks_zero]

@[simp] theorem gap_one_two : gap (ranks 1) 2 = 1 := by
  rw [gap_count (0 : Fin 1)]
  refine Fintype.card_eq_one_iff.mpr ⟨gapDomino, fun A => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  apply YoungDiagram.ext
  change (A.val.val 0).cells = domino.cells
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact single_nonempty (by decide) A.val
    · rw [Finset.mem_singleton.mp hx]
      exact single_tall (by decide) A
  · rw [single_size]
    simp [domino]

@[simp] theorem ranks_one_two : ranks 1 2 = 2 := by
  have h := gap_one_two
  rw [gap_at_succ, ranks_one] at h
  change ranks 1 2 - 1 = 1 at h
  omega

theorem gaps_mono_positive (hc : 0 < c) (hm : 0 < m) (hmn : m ≤ n) :
    gap (ranks c) m ≤ gap (ranks c) n := by
  by_cases h : c = 1
  · subst c; exact gaps_one_mono hm hmn
  · exact gaps_mono (by omega) hmn

theorem gap_pos_iff (hc : 0 < c) (n : ℕ) :
    0 < gap (ranks c) n ↔ c ≠ 1 ∨ n ≠ 1 := by
  by_cases h : c = 1
  · subst c
    rcases n with _|_|n
    · simp
    · simp
    · have hl := gaps_one_mono (m := 2) (n := n+2) (by decide) (by omega)
      rw [gap_one_two] at hl
      exact iff_of_true hl (Or.inr (by omega))
  · exact iff_of_true ((gap_zero c).symm.le.trans
      (gaps_mono (by omega) (Nat.zero_le n))) (Or.inl h)

end Critical.Young
