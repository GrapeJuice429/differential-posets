import TowerBoundary
import CritIntegral

/-!
# Gap growth at one and two colors

With two colors the singletons injection misses a single long column.
With one color lengthening the longest column twice misses a balanced
pair of columns. Thus a plateau in positive ranks has length at most two.
-/

noncomputable section
namespace Critical.Young
open YoungDiagram
open scoped Classical

variable {c m n a b : ℕ}

def columns (h : b ≤ a) : YoungDiagram where
  cells := (Finset.range a ×ˢ {0}) ∪ (Finset.range b ×ˢ {1})
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨s,t⟩ ⟨hi,hj⟩ hm
    change s ≤ i at hi
    change t ≤ j at hj
    simp only [Finset.mem_coe,Finset.mem_union,Finset.mem_product,Finset.mem_range,
      Finset.mem_singleton] at hm ⊢
    omega

theorem columns_size (h : b ≤ a) : (columns h).cells.card = a+b := by
  have hd : Disjoint (Finset.range a ×ˢ ({0} : Finset ℕ)) (Finset.range b ×ˢ {1}) := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ hm hn
    simp only [Finset.mem_product,Finset.mem_singleton] at hm hn
    omega
  simp only [columns,Finset.card_union_of_disjoint hd,Finset.card_product,Finset.card_range,
    Finset.card_singleton,mul_one]

theorem columns_len (h : b ≤ a) (j : ℕ) :
    (columns h).colLen j = if j = 0 then a else if j = 1 then b else 0 := by
  have he (i : ℕ) : i < (columns h).colLen j ↔ i < (if j = 0 then a else if j = 1 then b else 0) := by
    rw [← mem_iff_lt_colLen]
    simp only [columns,mem_mk,Finset.mem_union,Finset.mem_product,Finset.mem_range,
      Finset.mem_singleton]
    split_ifs <;> omega
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((he _).mp h))
    (le_of_not_gt fun h => lt_irrefl _ ((he _).mpr h))

theorem long_column (j : Fin c) (hn : 2 ≤ n) :
    ∃ A : DiagramsAt c n, ∀ l, ¬ hasSingle l A := by
  let μ := columns (Nat.zero_le n)
  let A : DiagramsAt c n := ⟨fun l => if l = j then μ else ⊥,by
    simp [μ,apply_ite,YoungDiagram.cells_bot,columns_size]⟩
  refine ⟨A,?_⟩
  intro l h
  obtain ⟨k,hk⟩ := (single_iff _ _).mp h
  by_cases hl : l = j
  · subst l
    simp only [A,if_true,μ,columns_len] at hk
    split_ifs at hk
    omega
  have hh : (0,k) ∈ A.val l := mem_iff_lt_colLen.mpr (by omega)
  simp [A,hl] at hh

theorem gaps_strict_two (hc : 2 ≤ c) (hn : 0 < n) :
    gap (ranks c) n < gap (ranks c) (n+1) := by
  let j : Fin c := ⟨0,by omega⟩
  let l : Fin c := ⟨1,by omega⟩
  have hj : j ≠ l := by simp [j,l]
  rw [gap_count j,gap_count j]
  apply Fintype.card_lt_of_injective_not_surjective _ (bump_other_inj hj)
  intro hs
  obtain ⟨B,hB⟩ := long_column j (n := n+1) (by omega)
  obtain ⟨A,he⟩ := hs ⟨B,hB j⟩
  have h : bump A.val l = B := congrArg Subtype.val he
  exact hB l (h ▸ bump_single l A.val)

theorem rowLen_bump (A : DiagramsAt c n) (j : Fin c) (k : ℕ) :
    ((bump A j).val j).rowLen k = (A.val j).rowLen k + if k = 0 then 1 else 0 := by
  have he (i : ℕ) : i < ((bump A j).val j).rowLen k ↔
      i < (A.val j).rowLen k + (if k = 0 then 1 else 0) := by
    rw [← mem_iff_lt_rowLen]
    simp only [bump,insertAt,Function.update_self,addBox,mem_mk,Finset.mem_insert,
      Prod.mk.injEq,mem_cells]
    rw [mem_iff_lt_rowLen]
    by_cases h : k = 0
    · subst k; simp only [if_true,true_and]; omega
    simp [h]
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((he _).mp h))
    (le_of_not_gt fun h => lt_irrefl _ ((he _).mpr h))

theorem lengthen_colLen (hn : 0 < n) (A : GapShape (0 : Fin 1) n) (k : ℕ) :
    ((lengthen hn A).val.val 0).colLen k =
      (A.val.val 0).colLen k + if k = 0 then 1 else 0 := by
  change ((bump (flip A.val) 0).val 0).transpose.colLen k = _
  rw [colLen_transpose,rowLen_bump,flip,rowLen_transpose]

theorem gaps_two_steps (hn : 2 ≤ n) :
    gap (ranks 1) n < gap (ranks 1) (n+2) := by
  let j := (0 : Fin 1)
  have hn' : 0 < n := by omega
  have hs : 0 < n+1 := by omega
  rw [gap_count j,gap_count j]
  apply Fintype.card_lt_of_injective_not_surjective _
    ((lengthen_inj hs).comp (lengthen_inj hn'))
  intro hit
  let a := n+2 - (n+2)/2
  let b := (n+2)/2
  have hab : b ≤ a := by unfold a b; omega
  have hb : 2 ≤ b := by unfold b; omega
  have ha : a ≤ b+1 := by unfold a b; omega
  let B : DiagramsAt 1 (n+2) := ⟨fun _ => columns hab,by
    simp [columns_size]
    unfold a b
    omega⟩
  have hB : ¬ hasSingle j B := by
    intro h
    obtain ⟨k,hk⟩ := (single_iff _ _).mp h
    change (columns hab).colLen k = 1 at hk
    rw [columns_len] at hk
    split_ifs at hk <;> omega
  obtain ⟨A,he⟩ := hit ⟨B,hB⟩
  have h (k : ℕ) := congrArg (fun C : GapShape (0 : Fin 1) (n+2) =>
    (C.val.val 0).colLen k) he
  simp only [Function.comp_apply,lengthen_colLen,B,columns_len] at h
  have hm : (A.val.val 0).colLen 1 ≤ (A.val.val 0).colLen 0 := by
    apply le_of_not_gt
    intro hg
    exact (lt_irrefl _ (mem_iff_lt_colLen.mp
      ((A.val.val 0).up_left_mem le_rfl (Nat.zero_le 1) (mem_iff_lt_colLen.mpr hg))))
  have h₀ := h 0
  have h₁ := h 1
  simp at h₀ h₁
  omega

theorem maxGap_eq (hc : 0 < c) (hp : 0 < gap (ranks c) n) :
    maxGap (ranks c) n = gap (ranks c) n := by
  refine le_antisymm (maxGap_le ?_) (gap_le_maxGap _ le_rfl)
  intro m hm
  by_cases h : m = 0
  · simpa [h] using hp
  exact gaps_mono_positive hc (by omega) hm

end Critical.Young
