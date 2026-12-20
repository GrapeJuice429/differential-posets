import SmallClassification
import SmallTernary
import SmallBinaryTwelve
import SmallOrderFour
import SmallMixedLines

/-!
# Classification of the marked possibilities at twelve

The binary and ternary projections cannot coexist. The parameter kills
all torsion, and the exclusion modulo four then reduces it to exponent
six. The two dimension bounds give a cyclic group of order two or three
in every nontrivial case. The integral norm constraints determine the
marked alternatives.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function Differential Finset
open scoped Classical

namespace Small.Diagram

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {D : Diagram 12 P V B}
  {a : V → ZMod 2} {b : V → ZMod 3}

theorem Solution.no_mixed (ha : D.Solution a) (hb : D.Solution b)
    (hna : a ≠ 0) (hnb : b ≠ 0) : False := by
  obtain ⟨i, hi⟩ := hb.ternary_high (by decide) hnb
  obtain ⟨j, hj, hj'⟩ := ha.binary_twelve_high hna
  have hij : i ≠ j := by
    rintro rfl
    have := ha.mixed_bound hb i
    omega
  by_cases ht : D.valence b i = 11
  · obtain ⟨e, he, hl⟩ := hb.maximal_pair ht hij
    have := hb.pair_lower he hij hl
    have := ha.mixed_bound hb j
    omega
  have hs : D.valence b i = 10 := by have := hb.valence_bound i; omega
  have hp := hb.nearly_max (i := i) (by omega)
  obtain ⟨k, hki, hkj⟩ := intersect_of_sum
    (show Fintype.card P < (D.others i (D.pairs b i)).card + (D.others j (D.pairs a j)).card by
      rw [D.others_pairs_card, D.others_pairs_card, D.points]
      omega)
  obtain ⟨e, he, hne, hke⟩ := D.mem_others.mp hki
  obtain ⟨f, hf, _, hkf⟩ := D.mem_others.mp hkj
  obtain ⟨he', hke'⟩ := D.mem_pairs.mp he
  obtain ⟨hf', hkf'⟩ := D.mem_pairs.mp hf
  have hline := D.pair_points (D.mem_line.mpr (D.mem_live.mp he').1) hke hne.symm hke'
  have := hb.pair_lower (D.mem_live.mp he').2 hne.symm hline
  have := ha.binary_endpoint (D.mem_live.mp hf').2 hkf hkf'
  have := ha.mixed_bound hb k
  omega

end Small.Diagram

namespace Prefix
open Small

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] [DecidableEq P] [DecidableEq V]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} (h : Prefix 12 D C)

include h

theorem twelve_six (x : TorCok C) : (6 : ℕ) • x = 0 := by
  have hx := h.annihilate x
  rw [show 12 = 3 * 4 by decide, mul_nsmul] at hx
  have hs := (h.solutionOf_valid (by decide) _ hx).twelve_four
  rw [show 6 = 3 * 2 by decide, mul_nsmul]
  exact (h.solutionOf_mul (by decide) _ hx).mp hs

theorem twelve_exponent : (∀ x : TorCok C, (2 : ℕ) • x = 0) ∨
    (∀ x : TorCok C, (3 : ℕ) • x = 0) := by
  by_contra! ht
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ht
  have hx' : (3 : ℕ) • ((2 : ℕ) • x) = 0 := by rw [← mul_nsmul]; exact h.twelve_six x
  have hy' : (2 : ℕ) • ((3 : ℕ) • y) = 0 := by rw [← mul_nsmul]; exact h.twelve_six y
  exact (h.solutionOf_valid (by decide) _ hy').no_mixed
    (h.solutionOf_valid (by decide) _ hx')
    (mt (h.solutionOf_zero (by decide) _ hy').mp hy)
    (mt (h.solutionOf_zero (by decide) _ hx').mp hx)

theorem twelve :
    (Subsingleton (TorCok C) ∧ Subsingleton (TorCok (C * Cᵀ))) ∨
    (Nonempty (TorCok C ≃+ ZMod 2) ∧
      (Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 0)) ∨
       Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 1)))) ∨
    (Nonempty (TorCok C ≃+ ZMod 3) ∧
      Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 3 (by decide) 0))) := by
  by_cases ht : Subsingleton (TorCok C)
  · exact Or.inl ⟨ht, h.gram_subsingleton ht⟩
  rcases h.twelve_exponent with hb | hc
  · obtain ⟨e⟩ := h.binary_group hb (fun _ _ ha hb => ha.binary_twelve_unique hb) ht
    exact Or.inr (Or.inl ⟨⟨e⟩, h.twelve_binary_planes ((torCokTranspose C h.injective).symm.trans e)⟩)
  · obtain ⟨e⟩ := h.ternary_group hc (fun _ _ ha hb => ha.ternary_unique hb) ht
    exact Or.inr (Or.inr ⟨⟨e⟩, h.twelve_ternary_pairing ((torCokTranspose C h.injective).symm.trans e)⟩)

end Prefix

variable {p : ℕ → ℕ} {X : Type*} [PartialOrder X] (o : Ordinary 12 p X)

theorem ordinary_classification_twelve :
    (Subsingleton (TorCok (upZ o 2)) ∧ Subsingleton (TorCok (upZ o 2 * (upZ o 2)ᵀ))) ∨
    (Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      (Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 2 (by decide) 0)) ∨
       Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 2 (by decide) 1)))) ∨
    (Nonempty (TorCok (upZ o 2) ≃+ ZMod 3) ∧
      Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 3 (by decide) 0))) :=
  (ordinary_prefix o).twelve

end
end TorsionRealization
