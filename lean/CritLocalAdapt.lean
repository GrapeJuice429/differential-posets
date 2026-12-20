import CritAdapt
import Mathlib.RingTheory.LocalRing.Module

/-!
# Adapted generators over a local ring

This version of the lift works over the local coefficient ring itself.
It allows arbitrary local coefficients in the original cyclic polynomials.
The implementation of the integral tower formulas uses the parallel
denominator-cleared construction in `CritAdapt` and `CritLift`.
-/

namespace Critical.Local
open Module Submodule Finset IsLocalRing
open scoped Classical
noncomputable section

variable {R E : Type} [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E]
  {b : ℕ} {H : Submodule R E} {d : Fin b → R} {v : Fin b → E}

local notation "𝔪" => maximalIdeal R
local notation "κ" => R ⧸ 𝔪
local notation "Y" => E ⧸ (𝔪 • (⊤ : Submodule R E))
local notation "π" => Submodule.mkQ (𝔪 • (⊤ : Submodule R E))
attribute [local instance] Ideal.Quotient.field

theorem residue_span [Module.Finite R E] (s : Set E) :
    span κ (π '' s) = ⊤ ↔ span R s = ⊤ := by
  rw [← restrictScalars_eq_top_iff R, restrictScalars_span R κ Ideal.Quotient.mk_surjective,
    ← map_span, IsLocalRing.map_mkQ_eq_top]

theorem residue_rank [Module.Free R E] [Module.Finite R E] :
    finrank κ Y = finrank R E := by
  letI : Module.Finite κ Y := Module.Finite.of_restrictScalars_finite R κ _
  apply le_antisymm
  · let B := Module.Free.chooseBasis R E
    conv_rhs => rw [finrank_eq_card_chooseBasisIndex]
    apply finrank_le_of_span_eq_top (v := π ∘ B)
    rw [Set.range_comp, residue_span, B.span_eq]
  · let B := Module.Free.chooseBasis κ Y
    choose f hf using fun i => Submodule.mkQ_surjective _ (B i)
    conv_rhs => rw [finrank_eq_card_chooseBasisIndex]
    apply finrank_le_of_span_eq_top (v := f)
    rw [← residue_span, ← Set.range_comp, show π ∘ f = ⇑B from funext hf, B.span_eq]

/-- A presentation of `E/H` with generators `v` and diagonal relations `d`. -/
structure Relations (H : Submodule R E) (d : Fin b → R) (v : Fin b → E) : Prop where
  chain : ∀ i j, i ≤ j → d j ∣ d i
  multiples : ∀ i, d i • v i ∈ H
  spanning : ∀ y, ∃ a : Fin b → R, y - (∑ i, a i • v i) ∈ H
  detect : ∀ a : Fin b → R, (∑ i, a i • v i) ∈ H → ∀ i, d i ∣ a i

namespace Relations

omit [IsLocalRing R] in
theorem coefficients (L : Relations H d v) (I : Ideal R) (x : E)
    (hx : x ∈ I • (⊤ : Submodule R E)) :
    ∃ a : Fin b → R, (∀ i, a i ∈ I) ∧ x - (∑ i, a i • v i) ∈ H := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    obtain ⟨a,ha⟩ := L.spanning y
    refine ⟨fun i => r * a i, fun i => I.mul_mem_right _ hr, ?_⟩
    simpa only [smul_sub, Finset.smul_sum, mul_smul] using H.smul_mem r ha
  · intro x y hx hy
    obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨c,hc,hy⟩ := hy
    refine ⟨fun i => a i + c i, fun i => I.add_mem (ha i) (hc i), ?_⟩
    simpa only [add_smul, Finset.sum_add_distrib, add_sub_add_comm] using H.add_mem hx hy

theorem independent (L : Relations H d v) :
    LinearIndepOn κ (fun i => π (v i)) {i | d i ∈ 𝔪} := by
  rw [linearIndepOn_iff'']
  intro t a ht ha hzero i hi
  choose c hc using fun i => Ideal.Quotient.mk_surjective (a i)
  have hq : π (∑ i, c i • v i) = 0 := by
    rw [map_sum]
    have hsm (j : Fin b) : π (c j • v j) = a j • π (v j) := by
      rw [map_smul, ← hc, ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul]
    simp_rw [hsm]
    rw [← Finset.sum_subset (Finset.subset_univ t) (fun j _ hj => by rw [ha j hj,zero_smul])]
    exact hzero
  obtain ⟨z,hz,hmem⟩ := L.coefficients 𝔪 _ ((Submodule.Quotient.mk_eq_zero _).mp hq)
  have hd : d i ∣ c i - z i := L.detect (fun j => c j - z j)
    (by simpa only [sub_smul, Finset.sum_sub_distrib] using hmem) i
  rw [← hc,Ideal.Quotient.eq_zero_iff_mem]
  exact (sub_add_cancel (c i) (z i)) ▸ (maximalIdeal R).add_mem ((maximalIdeal R).mem_of_dvd hd (ht hi)) (hz i)

variable [Module.Free R E] [Module.Finite R E]

theorem index_lt (L : Relations H d v) (j : Fin b) (hj : d j ∈ 𝔪) :
    j.val < finrank R E := by
  letI : Module.Finite κ Y := Module.Finite.of_restrictScalars_finite R κ _
  have hi : LinearIndepOn κ (fun i => π (v i)) ((Iic j : Finset (Fin b)) : Set (Fin b)) :=
    L.independent.mono fun i h => (maximalIdeal R).mem_of_dvd (L.chain i j (mem_Iic.mp h)) hj
  have hle := Submodule.finrank_le (span κ
    ((fun i => π (v i)) '' ((Iic j : Finset (Fin b)) : Set (Fin b))))
  have hdim := span_rank (K := κ) (I := Iic j) (v := fun i => π (v i)) hi
  rw [hdim, Fin.card_Iic, residue_rank] at hle
  exact hle

set_option maxHeartbeats 600000 in
theorem adapt (L : Relations H d v) (hb : finrank R E ≤ b) :
    ∃ w : Fin b → E, (∀ i, w i - v i ∈ H) ∧
      ∀ y, ∃ a : Fin b → R, (∑ i ∈ prefixSet b (finrank R E), a i • w i) = y := by
  letI : Module.Finite κ Y := Module.Finite.of_restrictScalars_finite R κ _
  let S := prefixSet b (finrank R E)
  let I := univ.filter fun i => d i ∈ 𝔪
  let V := fun i => π (v i)
  let K := span κ (H.map π : Set Y)
  have hm (x : Y) : x ∈ K ↔ x ∈ H.map π := by
    change x ∈ restrictScalars R (span κ (H.map π : Set Y)) ↔ _
    rw [restrictScalars_span R κ Ideal.Quotient.mk_surjective, span_eq]
  have hs : S.card = finrank κ Y := by rw [residue_rank]; exact card_prefixSet hb
  have hi : I ⊆ S := fun i h => mem_prefixSet.mpr (L.index_lt i (mem_filter.mp h).2)
  have hind : LinearIndepOn κ V (I : Set (Fin b)) :=
    L.independent.mono fun _ h => (mem_filter.mp h).2
  have hrest : ∀ i ∉ I, V i ∈ K := by
    intro i h
    have hd : IsUnit (d i) := notMem_maximalIdeal.mp
      (fun hi => h (mem_filter.mpr ⟨mem_univ _,hi⟩))
    apply (hm _).mpr
    refine ⟨v i, ?_, rfl⟩
    obtain ⟨a,ha⟩ := hd.exists_left_inv
    simpa only [← mul_smul,ha,one_smul] using H.smul_mem a (L.multiples i)
  have hspan : span κ (V '' (I : Set (Fin b))) ⊔ K = ⊤ := by
    let W := span κ (V '' (I : Set (Fin b))) ⊔ K
    have hv : ∀ i, V i ∈ W := by
      intro i
      by_cases h : i ∈ I
      · exact mem_sup_left (subset_span ⟨i,h,rfl⟩)
      · exact mem_sup_right (hrest i h)
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨a,hz⟩ := L.spanning x
    have hmem : π (x - (∑ i, a i • v i)) ∈ W :=
      mem_sup_right ((hm _).mpr ⟨_,hz,rfl⟩)
    rw [map_sub, map_sum] at hmem
    have hsum : (∑ i, π (a i • v i)) ∈ W := by
      apply W.sum_mem
      intro i _
      rw [map_smul]
      exact W.smul_of_tower_mem (a i) (hv i)
    simpa only [sub_add_cancel] using W.add_mem hmem hsum
  obtain ⟨w,hw,hw'⟩ := adapt_basis K hs I hi V hind hrest hspan
  choose u hu hq using fun i => mem_map.mp ((hm _).mp (hw i))
  let t := fun i => u i + v i
  have he : π ∘ t = w := by
    funext i
    change π (u i + v i) = _
    rw [map_add, hq]
    exact sub_add_cancel _ _
  refine ⟨t, fun i => by simpa [t] using hu i, ?_⟩
  have htop : span R (t '' (S : Set (Fin b))) = ⊤ := by
    rw [← residue_span, ← Set.image_comp, he, hw']
  intro y
  exact finset_span_coefficients t S y (by rw [htop]; exact mem_top)

end Relations
end
end Critical.Local
