import TowerGapGrowth
import TowerLinear
import TowerDepth

/-!
# The first-row and first-coefficient arguments in §3

The leading successor in row order and the highest occupied component
give an explicit nonzero coordinate after applying the up map. The
second calculation extracts the linear normal coefficient by evaluation
at zero and at the parameter.
-/

noncomputable section
namespace Critical
open Finset

namespace Young
open YoungDiagram
open scoped Classical Matrix
variable {c n : ℕ}

/-- Strict lexicographic comparison of the sequences of row lengths. -/
def rowLex (μ ν : YoungDiagram) : Prop :=
  ∃ k, (∀ j < k, μ.rowLen j = ν.rowLen j) ∧ μ.rowLen k < ν.rowLen k

theorem bump_lex {A B : DiagramsAt c n} {j : Fin c} (h : rowLex (A.val j) (B.val j)) :
    rowLex ((bump A j).val j) ((bump B j).val j) := by
  obtain ⟨k,he,hk⟩ := h
  exact ⟨k,fun i hi => by rw [rowLen_bump,rowLen_bump,he i hi],
    by rw [rowLen_bump,rowLen_bump]; exact Nat.add_lt_add_right hk _⟩

theorem bump_greatest {A : DiagramsAt c n} {B : DiagramsAt c (n+1)} {j : Fin c}
    (h : Edge A.val B.val j) (hne : B ≠ bump A j) :
    rowLex (B.val j) ((bump A j).val j) := by
  refine ⟨0,by simp,?_⟩
  rw [rowLen_bump,if_pos rfl]
  by_contra! hh
  apply hne
  apply Subtype.ext
  symm
  apply eq_of_le_size _ (by unfold size; rw [B.property,(bump A j).property])
  intro k
  by_cases hk : k = j
  · subst k
    simp only [bump,insertAt,Function.update_self]
    apply cells_subset_iff.mp
    apply insert_subset
    · exact mem_iff_lt_rowLen.mpr hh
    exact cells_subset_iff.mpr h.2.1
  exact le_of_eq (((bump_edge A j).1 k hk).symm.trans (h.1 k hk))

/-- Choose an occupied shape of largest size in color j and, among
these, largest first row. Its leading term cannot cancel. -/
theorem highest_color (R : Type*) [Field R] (d : Fin c → ℕ) (j : Fin c) (hj : (d j : R) ≠ 0)
    {v : DiagramsAt c n → R} (hv : v ≠ 0) :
    ∃ A, v A ≠ 0 ∧ (∀ B, v B ≠ 0 → (B.val j).cells.card ≤ (A.val j).cells.card) ∧
      ((matrix d n).map (Int.castRingHom R) *ᵥ v) (bump A j) = (d j : R) * v A ∧
      ((matrix d n).map (Int.castRingHom R) *ᵥ v) (bump A j) ≠ 0 := by
  let s := univ.filter (fun B => v B ≠ 0)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  obtain ⟨C,hC,hmax⟩ := s.exists_max_image (fun B => (B.val j).cells.card)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  let t := s.filter (fun B => (B.val j).cells.card = (C.val j).cells.card)
  obtain ⟨A,hA,hw⟩ := t.exists_max_image (fun B => width B j) ⟨C,mem_filter.mpr ⟨hC,rfl⟩⟩
  obtain ⟨ha,hAC⟩ := mem_filter.mp hA
  have hne := (mem_filter.mp ha).2
  have hm (B) (h : v B ≠ 0) : (B.val j).cells.card ≤ (A.val j).cells.card :=
    (hmax B (mem_filter.mpr ⟨mem_univ _,h⟩)).trans_eq hAC.symm
  refine ⟨A,hne,hm,?_⟩
  suffices e : ((matrix d n).map (Int.castRingHom R) *ᵥ v) (bump A j) = (d j : R) * v A from
    ⟨e,e.trans_ne (mul_ne_zero hj hne)⟩
  rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem A (mem_univ _)]
  · simp [matrix,weight_edge d (bump_edge A j)]
  intro B _ hBA
  by_cases hb : v B = 0
  · rw [hb,mul_zero]
  by_cases hle : B.val ≤ (bump A j).val
  · obtain ⟨k,hk⟩ := exists_edge hle (by unfold size; rw [B.property,(bump A j).property])
    have he := (bump_edge A j).2.2
    have hjk : j = k := by
      by_contra h
      rw [← hk.1 _ h] at he
      have := hm B hb
      omega
    subst k
    have ht : B ∈ t := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,by
      have := hk.2.2
      omega⟩
    exact (not_lt.mpr (hw B ht) (triangular hBA hle)).elim
  simp [matrix,weight_zero d hle]

end Young

namespace Walk
open Polynomial

variable {n m r : ℕ}

theorem eval_first_difference (p : Walk n m) (hr : 0 < r) (hp : 0 < p.downs) :
    (p.poly r).eval (r : ℤ) - (p.poly r).eval 0 = r * (p.coefficients r 1 : ℤ) := by
  rw [p.expansion hr,eval_finset_sum,eval_finset_sum,← sum_sub_distrib,
    sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [falling_succ,mul_comm]
  intro j hj he
  by_cases h : j = 0
  · subst j; simp
  have h0 : (falling r j).eval 0 = 0 := by
    rw [falling,eval_prod]
    exact prod_eq_zero (mem_range.mpr (by omega : 0 < j)) (by simp)
  have h1 : (falling r j).eval (r : ℤ) = 0 := by
    rw [falling,eval_prod]
    exact prod_eq_zero (mem_range.mpr (by omega : 1 < j)) (by simp)
  simp [h0,h1]

theorem eval_first_strict (p : Walk n m) (hr : 0 < r) (hp : 0 < p.downs) (hd : p.depth = 0) :
    (p.poly r).eval 0 < (p.poly r).eval (r : ℤ) := by
  apply sub_pos.mp
  rw [p.eval_first_difference hr hp]
  exact mul_pos (by omega) (Int.natCast_pos.mpr (p.linear_positive hr hp hd))

end Walk
end Critical
