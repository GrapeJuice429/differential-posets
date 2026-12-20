import CritExamples
import CritCounter

/-!
# Small-rank boundaries

These computations use the entire representation ring of the standard
tower. In rank two, induction followed by restriction in the operator
product UD yields the two-by-two all-ones matrix.
-/

namespace Critical.Examples
open Gaetz Virtual Polynomial Finset
open scoped Classical
noncomputable section

/-- The one-dimensional rank has zero full critical matrix for any word sum. -/
theorem one_laplacian (p : WordSum 1) : laplacian (Standard.V Unit p) = 0 := by
  have h := (Standard.tower Unit).system.annihilator (Standard.tower Unit).rank_zero 1
  have hL : levels (Young.ranks 1) 1 0 = {0} := by
    ext i
    rw [mem_levels, mem_singleton]
    by_cases hi : i ≤ 1
    · interval_cases i <;> simp
    · omega
  rw [unit_ranks,levelPoly,hL,prod_singleton,rootAt_zero] at h
  unfold Standard.V
  rw [DualTower.laplacian_eq,criticalMatrix_eq,centered_factor,_root_.map_mul,h,zero_mul,
    neg_zero]

theorem one_group (p : WordSum 1) : Subsingleton (K (Standard.V Unit p)) := by
  let e := (unit_group p).some.trans (small_eq (n := 1) (by decide) _).some
  have he : Subsingleton (criticalBlocks small 1 1 (p.poly 1)) := by
    have h : shortPoly small 1 1 = 1 := by
      rw [shortPoly, show (levels small 1 0).erase 0 = ∅ from by decide, prod_empty]
    unfold criticalBlocks
    rw [h, show maxGap small 1 - 1 = 0 from by decide]
    letI := block_one (shortRelation 1 1 (p.poly 1))
    infer_instance
  exact e.injective.subsingleton

theorem one_units (p : WordSum 1) {s : Fin 1 → ℕ}
    (h : Smith (laplacian (Standard.V Unit p)) s) : unitCount s = 0 := by
  rw [one_laplacian] at h
  have hz := (h.dvd_first Nat.one_pos 0).mpr (fun _ => ⟨0,by simp⟩)
  exact (h.chain.unitCount_zero Nat.one_pos).mpr (by rw [Nat.eq_zero_of_zero_dvd hz]; decide)

theorem irrep_card_two : Fintype.card (IrreducibleCharacter (Wreath Unit 2)) = 2 := by
  rw [← Module.finrank_pi ℤ]
  change ranks (fun n => Virtual (Wreath Unit n)) 2 = 2
  rw [unit_ranks,Young.ranks_small _ (by decide)]
  rfl

theorem two_multiplicity (χ : IrreducibleCharacter (Wreath Unit 1))
    (ψ : IrreducibleCharacter (Wreath Unit 2)) : multiplicity (stdIncl Unit 1) ψ χ = 1 := by
  have he : charDegree ψ ^ 2 ≤ Fintype.card (Wreath Unit 2) := by
    rw [← sum_degree_squares]
    exact single_le_sum (f := fun χ => charDegree χ ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ ψ)
  norm_num [Standard.order,Nat.factorial] at he
  have hh : charDegree ψ = 1 := by nlinarith [charDegree_pos ψ]
  apply Int.cast_injective (α := ℂ)
  rw [multiplicity_cast,branching_zero _ (by simp [Standard.order]),charDegree_one,hh]
  simp

theorem two_W (x : Virtual (Wreath Unit 2)) (ψ : IrreducibleCharacter (Wreath Unit 2)) :
    (Standard.tower Unit).system.W 2 x ψ = ∑ χ, x χ := by
  have hc : Fintype.card (IrreducibleCharacter (Wreath Unit 1)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨trivialChar _,trivial_rank_unique (by simp [Standard.order])⟩
  change ind (stdIncl Unit 1) (res (stdIncl Unit 1) x) ψ = _
  simp only [ind_apply,res_apply,two_multiplicity,one_mul,sum_const,card_univ,hc,one_smul]

theorem two_action (x : Virtual (Wreath Unit 2)) (ψ : IrreducibleCharacter (Wreath Unit 2)) :
    laplacian (Standard.V Unit (squareSum 1)) x ψ = 4 * x ψ - 2 * ∑ χ, x χ := by
  unfold Standard.V
  rw [DualTower.laplacian_eq,squareSum_poly,criticalMatrix,eval_pow,eval_X,
    _root_.map_pow,aeval_X,pow_two ((Standard.tower Unit).system.W _),
    LinearMap.sub_apply,Module.End.mul_apply,Pi.sub_apply]
  rw [two_W]
  norm_num
  change (∑ χ, (Standard.tower Unit).system.W 2 x χ) = 2 * ∑ χ, x χ
  simp [two_W,irrep_card_two]

/-- The full matrix of UDUD, as opposed to restriction to the augmentation kernel. -/
theorem two_matrix :
    LinearMap.toMatrix' (laplacian (Standard.V Unit (squareSum 1))) =
      (4 : ℤ) • (1 : Matrix (IrreducibleCharacter (Wreath Unit 2))
        (IrreducibleCharacter (Wreath Unit 2)) ℤ) - (2 : ℤ) • Matrix.of (fun _ _ => (1:ℤ)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply,two_action]
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.of_apply]
  simp

theorem two_smith : Smith (laplacian (Standard.V Unit (squareSum 1))) ![2,0] := by
  have h := smith_exists (laplacian (Standard.V Unit (squareSum 1)))
  rw [Module.finrank_pi, irrep_card_two] at h
  obtain ⟨s,hs⟩ := h
  have hp : (mixedWord (by decide : 1 ≤ 2)).poly 1 = X^2 := by
    rw [mixedWord_poly]
    norm_num [falling_succ, falling_zero]
    ring
  have ht := hs
  unfold Standard.V at ht
  rw [DualTower.laplacian_eq,squareSum_poly,← hp] at ht
  obtain ⟨h₀,h₁,_⟩ := (Standard.tower Unit).system.rank_two_mixed (Standard.tower Unit).rank_zero
    (by rw [unit_ranks, Young.gap_one]) ht
  have he : s = ![2,0] := by funext i; fin_cases i <;> assumption
  rwa [he] at hs

/-- The leading normal coefficient makes the original common-divisor
hypothesis impossible. -/
theorem leading_gcd {c : ℕ → ℕ} {k d : ℕ} (hc : c k = 1) (hd : 1 < d) :
    ¬ (∀ i ≤ k, d ∣ c i) := by
  intro h
  have h₁ := h k le_rfl
  rw [hc,Nat.dvd_one] at h₁
  omega

def twoRising : WordSum 2 :=
  WordSum.single (Walk.risingWord (by decide : 2 ≤ 4))
    (by rw [Walk.risingWord_downs]; decide)

theorem two_rising :
    (∀ i ≤ 2, risingCoeff 2 i = [2,4,1].getD i 0) ∧
      (rising 1 2).eval 2 = 12 ∧ interiorGcd 2 2 (rising 1 2) (risingCoeff 2) = 2 ∧
      Smith (laplacian (Standard.V Unit twoRising)) ![5,0] := by
  have he : (rising 1 2).eval 2 = 12 := by norm_num [rising_succ,rising_zero]
  refine ⟨?_,he,?_,?_⟩
  · intro i hi
    interval_cases i <;> decide
  · rw [interiorGcd,show ((2:ℕ):ℤ) = 2 from rfl,he]
    decide
  · have h := smith_exists (laplacian (Standard.V Unit twoRising))
    rw [Module.finrank_pi,irrep_card_two] at h
    obtain ⟨t,ht⟩ := h
    have hh := ht
    unfold Standard.V at hh
    rw [DualTower.laplacian_eq,twoRising,WordSum.single_poly,Walk.risingWord_poly] at hh
    obtain ⟨h₀,h₁,_⟩ := (Standard.tower Unit).system.rank_two_rising
      (Standard.tower Unit).rank_zero (by rw [unit_ranks,Young.gap_one]) hh
    have he' : t = ![5,0] := by funext i; fin_cases i <;> assumption
    rwa [he'] at ht

end
end Critical.Examples
