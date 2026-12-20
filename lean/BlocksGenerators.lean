import BlocksPalette
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Nat.Log

/-! # The generator budget in the gluing construction

Choose a largest subset with the doubling bound. Adjoining an element
outside the generated subgroup multiplies its order by at least two.
This proves the bound for every subgroup, including the zero subgroup. -/

namespace TorsionRealization.Round
open Finset
open scoped Classical
variable {A : Type} [AddCommGroup A] [Fintype A]

private lemma doubles {K L : AddSubgroup A} (h : K < L) : Nat.card K * 2 ≤ Nat.card L := by
  have lt : Nat.card K < Nat.card L :=
    lt_of_not_ge fun le => h.ne (AddSubgroup.eq_of_le_of_card_ge h.le le)
  obtain ⟨q,hq⟩ := AddSubgroup.card_dvd_of_le h.le
  have ge : 2 ≤ q := by
    by_contra! hq'
    have le := Nat.mul_le_mul_left (Nat.card K) (show q ≤ 1 by omega)
    omega
  rw [hq]
  exact Nat.mul_le_mul_left _ ge

theorem generator_budget (J : AddSubgroup A) :
    ∃ s : Finset A, 0 ∉ s ∧ AddSubgroup.closure (s : Set A) = J ∧
      2^s.card ≤ Nat.card J ∧ s.card ≤ Nat.log 2 (Fintype.card A) := by
  let K (s : Finset A) := AddSubgroup.closure (s : Set A)
  let good (s : Finset A) := 0 ∉ s ∧ K s ≤ J ∧ 2^s.card ≤ Nat.card (K s)
  let S := univ.filter good
  have he : (∅ : Finset A) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,by simp,?_,?_⟩
    · exact (AddSubgroup.closure_le J).mpr (by simp)
    · simpa using (Nat.card_pos (α := ↥(K ∅)))
  obtain ⟨s,hs,maximal⟩ := exists_max_image S Finset.card ⟨_,he⟩
  obtain ⟨nz,sub,pow⟩ := (mem_filter.mp hs).2
  have eq : K s = J := by
    apply le_antisymm sub
    intro x hx
    by_contra outside
    have hx0 : x ≠ 0 := by rintro rfl; exact outside (K s).zero_mem
    have fresh : x ∉ s := fun e => outside (AddSubgroup.subset_closure e)
    let t := insert x s
    have add : K s < K t := by
      apply lt_of_le_not_ge (AddSubgroup.closure_mono (show (s : Set A) ⊆ (t : Set A)
        from fun _ h => mem_insert_of_mem h))
      exact fun h => outside (h (AddSubgroup.subset_closure (show x ∈ t from mem_insert_self _ _)))
    have sub' : K t ≤ J := by
      apply (AddSubgroup.closure_le J).mpr
      intro y hy
      rcases mem_insert.mp (show y ∈ insert x s from hy) with rfl | h
      · exact hx
      · exact sub (AddSubgroup.subset_closure h)
    have ct : t.card = s.card+1 := card_insert_of_notMem fresh
    have pt : 2^t.card ≤ Nat.card (K t) := by
      rw [ct,pow_succ]
      exact (Nat.mul_le_mul_right 2 pow).trans (doubles add)
    have more := maximal t (mem_filter.mpr ⟨mem_univ _,by simp [t,hx0.symm,nz],sub',pt⟩)
    omega
  rw [eq] at pow
  refine ⟨s,nz,eq,pow,Nat.le_log_of_pow_le (by decide) (pow.trans ?_)⟩
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun x : J => x.val) Subtype.val_injective

end TorsionRealization.Round
