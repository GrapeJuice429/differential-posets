import ExampleTernaryIncidence
import BlocksSizes
import Mathlib.Data.Sym.Card

/-!
# Pair counts and the differential identities at twelve

A pair in a common star is covered there, or by its unique triangle,
according to the gap table. Disjoint lines have no common upper row.
-/
namespace TorsionRealization.TwelveTernary
open Finset Graph Matrix
open scoped Classical
noncomputable section

lemma local_pair (p a b) :
    hits (fun k => slot p a ∈ atRow p k ∧ slot p b ∈ atRow p k) = together a b := by
  rw [hits.congr (q := fun k => a ∈ localRow k ∧ b ∈ localRow k)
    (fun _ => and_congr local_mem local_mem),hits.eq_card]
  rfl

lemma triangle_pair (p : Point) {a b : Slot} (ne : a ≠ b) :
    hits (fun T : Triangle => slot p a ∈ T.val ∧ slot p b ∈ T.val) =
      if gap a b then 1 else 0 := by
  rcases a with _ | a
  · rw [hits.eq_zero.mpr (fun T h => no_tip T p h.1)]
    rfl
  rcases b with _ | b
  · rw [hits.eq_zero.mpr (fun T h => no_tip T p h.2)]
    rfl
  have h : p+a ≠ p+b := fun e => ne (congrArg some (add_left_cancel e))
  simp only [slot,two_count h,flag,add_sub_cancel_left,gap,decide_eq_true_eq]

lemma common_pair {p i j} (ne : i ≠ j) (hi : i ∈ fan p) (hj : j ∈ fan p) :
    hits (fun u => i ∈ block u ∧ j ∈ block u) = 1 := by
  have off (q : Point) (_ : q ∈ univ) (e : q ≠ p) :
      hits (fun k => i ∈ atRow q k ∧ j ∈ atRow q k) = 0 :=
    hits.eq_zero.mpr fun k h => e (base.common_unique ne
      (atRow_subset _ _ h.1) (atRow_subset _ _ h.2) hi hj)
  rw [split_rows (fun b => i ∈ b ∧ j ∈ b),sum_eq_single_of_mem p (mem_univ p) off]
  obtain ⟨a,rfl⟩ := slot_exists hi
  obtain ⟨b,rfl⟩ := slot_exists hj
  have n : a ≠ b := fun e => ne (congrArg (slot p) e)
  rw [local_pair, triangle_pair p n,pair_count _ _ n]

lemma pair_hits {i j : Vertex} (ne : i ≠ j) :
    hits (fun u => i ∈ block u ∧ j ∈ block u) =
      hits (fun p => i ∈ fan p ∧ j ∈ fan p) := by
  by_cases h : ∃ p, i ∈ fan p ∧ j ∈ fan p
  · obtain ⟨p,hi,hj⟩ := h
    rw [common_pair ne hi hj,eq_comm,hits.eq_one]
    exact ⟨p,⟨hi,hj⟩,fun q k => base.common_unique ne k.1 k.2 hi hj⟩
  have off : ∀ p, ¬(i ∈ fan p ∧ j ∈ fan p) := fun p k => h ⟨p,k⟩
  rw [hits.eq_zero.mpr off,hits.eq_zero]
  rintro (⟨p,k⟩|T) ⟨hi,hj⟩
  · exact off p ⟨atRow_subset p k hi,atRow_subset p k hj⟩
  exact h (common_point T hi hj)

theorem differential : Prefix 12 base.D C where
  pos := base.positive
  points := base.points
  lines := incidence_binary _
  blocks := incidence_binary _
  lines_nonempty := incidence_rows base.covered
  blocks_nonempty := incidence_rows block_nonempty
  stars := base.dot
  gram := by
    intro i j
    rw [show (∑ b, C b i * C b j) =
          (hits (fun b => i ∈ block b ∧ j ∈ block b) : ℤ) from
        incidence_dot (fun b => i ∈ block b) (fun b => j ∈ block b),
      show (∑ p, base.D i p * base.D j p) =
          (hits (fun p => i ∈ fan p ∧ j ∈ fan p) : ℤ) from
        incidence_dot (fun p => i ∈ fan p) (fun p => j ∈ fan p)]
    by_cases h : i = j
    · subst j
      simp only [and_self,row_total,Nat.cast_add,Stars.deg]
      rw [add_comm]
      rfl
    · rw [if_neg h,add_zero,pair_hits h]

theorem vertex_count : Fintype.card Vertex = 90 := by
  rw [Fintype.card_sum,Sym2.card,ZMod.card,Nat.choose_two_right]

lemma total_by_lines : (∑ u, (block u).card) = 1236 := by
  simp_rw [← hits.member]
  unfold hits
  rw [sum_comm]
  change (∑ i, hits fun u => i ∈ block u) = _
  simp_rw [row_total]
  rw [sum_add_distrib,sum_const,card_univ,vertex_count,smul_eq_mul,Layout.degree_total]

lemma total_by_rows :
    (∑ u, (block u).card) = 12 * 93 + Fintype.card Triangle * 3 := by
  have tri_size (T : Triangle) : T.val.card = 3 := by
    obtain ⟨x,y,z,h,e⟩ := T.property
    exact (congrArg card e).trans h.card
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [block,atRow, card_image_of_injective _ (slot_injective _),total,tri_size,
    sum_const,card_univ,ZMod.card,smul_eq_mul]

theorem forty_triangles : Fintype.card Triangle = 40 := by
  have e := total_by_rows.symm.trans total_by_lines
  omega

theorem upper_count : Fintype.card Upper = 580 := by
  rw [Fintype.card_sum,Fintype.card_prod,ZMod.card,Fintype.card_fin,forty_triangles]

end
end TorsionRealization.TwelveTernary
