import BlocksSizes
import SpreadExample
import BlocksSelect
import Mathlib.Data.Sym.Card

/-! # The two top rank sizes in the parameter-64 family -/
namespace TorsionRealization
open Finset Graph Round
open scoped Classical
noncomputable section

namespace Table64

abbrev P := Point 63
abbrev V := Line P
abbrev plane := Batches.plane 63

lemma point_count : Fintype.card P = 64 := plane.points
lemma vertex_count : Fintype.card V = 2144 := by
  rw [Fintype.card_sum,Sym2.card,point_count,Nat.choose_two_right]

lemma weighted_count {I : Type} [Fintype I] (sz : Fintype.card I = 65)
    (a : I → A) (f : I → ℕ) (hf : ∀ i, f i = if a i = 0 then 28 else 33)
    (ct : ∀ b, b ≠ 0 → hits (fun i => a i = b) = 9) : ∑ i, f i = 2135 := by
  have h₁ := hits.total a
  rw [← add_sum_erase _ _ (mem_univ (0 : A)),sum_congr rfl
    (show ∀ b ∈ univ.erase (0:A), hits (fun i => a i = b) = 9 from
      fun _ hb => ct _ (mem_erase.mp hb).1),sum_const,card_erase_of_mem (mem_univ _),
    card_univ,card_A,smul_eq_mul,sz] at h₁
  have two : hits (fun i => a i = 0) = 2 := by omega
  rw [hits.eq_card] at two
  have rest := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => a i = 0)
  rw [two,card_univ,sz] at rest
  simp_rw [hf]
  rw [← sum_filter_add_sum_filter_not univ (fun i => a i = 0)]
  rw [sum_congr rfl (show ∀ i ∈ univ.filter (fun i => a i = 0),
        (if a i = 0 then 28 else 33) = 28 from fun _ h => if_pos (mem_filter.mp h).2),
    sum_congr rfl (show ∀ i ∈ univ.filter (fun i => ¬a i = 0),
        (if a i = 0 then 28 else 33) = 33 from fun _ h => if_neg (mem_filter.mp h).2)]
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,two]
  omega

lemma sizes (L : Layout plane) (a : V → A)
    (ct : ∀ p : P, ∀ b, b ≠ 0 → hits (fun v : fan p => a v = b) = 9)
    (sz : ∀ p, (L.family p).card = 766)
    (repsAt : ∀ p, ∀ v ∈ fan p, reps (L.family p) v = if a v = 0 then 28 else 33) :
    L.sizes 0 = 1 ∧ L.sizes 1 = 64 ∧ L.sizes 2 = 2144 ∧ L.sizes 3 = 53760 := by
  have each (p : P) : (∑ v, reps (L.family p) v) = 2135 := by
    rw [L.star_reps]
    change (∑ v ∈ fan p, reps (L.family p) v) = _
    rw [← sum_coe_sort (fan p) (reps (L.family p))]
    exact weighted_count (I := fan p) (by rw [Fintype.card_coe,Graph.size,point_count])
      (fun v => a v) (fun v => reps (L.family p) v) (fun v => repsAt p _ v.2) (ct p)
  refine ⟨rfl,point_count,vertex_count,?_⟩
  change Fintype.card L.Top = _
  have h := L.count_top
  simp only [each,sz,sum_const,smul_eq_mul,card_univ,point_count,vertex_count] at h
  omega

end Table64
end
end TorsionRealization
