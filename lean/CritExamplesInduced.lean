import CritExamplesCubic

/-!
# The induced-permutation calculation at ranks six and three

This evaluates each block in the table using the actual one-color ranks.
-/

namespace Critical.Examples
open Polynomial Finset
noncomputable section

theorem truncated_small {n : ℕ} (h : 2 ≤ n) (hn : n ≤ 7) :
    shortPoly small 1 n = falling 1 (n-1) := by
  have hg : ∀ j, 2 ≤ j → j ≤ n → 0 < gap small j := by
    intro j hj hj'
    have h7 := hj'.trans hn
    interval_cases j <;> decide
  have he := boundary_poly (p := small) rfl rfl hg h
  rw [first_factor (p := small) rfl, Nat.cast_one, one_mul] at he
  exact mul_left_cancel₀ (X_sub_C_ne_zero _) he

theorem upper_centered :
    centered 1 6 (falling 1 3) = falling 1 3 - C (120:ℤ) := by
  unfold centered
  congr 2
  norm_num [falling_succ, falling_zero]

theorem upper_short :
    shortRelation 1 6 (falling 1 3) = X^2 + 3*X + 20 := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (((1:ℕ):ℤ)*((6:ℕ):ℤ)))
  rw [← centered_factor, upper_centered]
  norm_num [falling_succ, falling_zero]
  ring

theorem lower_short :
    shortRelation 1 3 (rising 1 3) = X^2 + 9*X + 38 := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (((1:ℕ):ℤ)*((3:ℕ):ℤ)))
  rw [← centered_factor, centered]
  norm_num [rising_succ, rising_zero]
  ring

theorem upper_size :
    Nat.card (Block (falling 1 5) (X^2 + 3*X + 20)) = 240 * 109440 := by
  rw [falling,block_card]
  · norm_num [range_add_one]
  · intro i _
    norm_num
    positivity

theorem lower_size :
    Nat.card (Block (falling 1 2) (X^2 + 9*X + 38)) = 2 * 912 := by
  rw [falling,block_card]
  · norm_num [range_add_one]
  · intro i _
    norm_num
    positivity

theorem upper_first :
    Nonempty (Block (shortPoly small 1 6) (shortRelation 1 6 (falling 1 3)) ≃ₗ[ℤ]
      ZMod 240 × ZMod 109440) := by
  have hp := shortRelation_size (falling_monic 1 3) (by simp) 1 6
  rw [upper_short, falling_degree] at hp
  rw [truncated_small (by decide) (by decide), upper_short]
  refine ⟨(blockComm _ _).trans (nonsplit (a := -960) (b := -1200) hp.1 hp.2 ?_
    (by decide) (by decide) ?_).some⟩
  · refine ⟨X^3 - 13*X^2 + 54*X + 48, ?_⟩
    norm_num [falling_succ, falling_zero]
    ring
  · rw [Nat.card_congr (blockComm _ _).toEquiv]
    exact upper_size

theorem lower_first :
    Nonempty (Block (shortPoly small 1 3) (shortRelation 1 3 (rising 1 3)) ≃ₗ[ℤ]
      ZMod 2 × ZMod 912) := by
  rw [truncated_small (by decide) (by decide), lower_short]
  apply nonsplit (a := 38) (b := 10) (falling_monic _ _) (falling_degree _ _)
    _ (by decide) (by decide) lower_size
  refine ⟨1, ?_⟩
  norm_num [falling_succ, falling_zero]
  ring

theorem upper_second :
    Nonempty (Block (levelPoly small 1 6 1) (centered 1 6 (falling 1 3)) ≃ₗ[ℤ]
      (Fin 3 → ZMod 120)) := by
  have he : levelPoly small 1 6 1 = falling 1 3 := by
    rw [levelPoly, show levels small 6 1 = {4,5,6} from by decide]
    norm_num [rootAt, falling_succ, falling_zero]
    ring
  have h := scalar_block (falling_monic 1 3) 120
  rw [falling_degree] at h
  rw [he, upper_centered]
  exact h

theorem upper_last {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ 3) :
    Nonempty (Block (levelPoly small 1 6 j) (centered 1 6 (falling 1 3)) ≃ₗ[ℤ] ZMod 120) := by
  have he : levelPoly small 1 6 j = (X-C (0:ℤ)) := by
    have hl : levels small 6 j = {6} := by interval_cases j <;> decide
    rw [levelPoly,hl,prod_singleton,rootAt_self]
  rw [he]
  have h := linear_block (centered 1 6 (falling 1 3)) 0
  rw [upper_centered] at h ⊢
  have hv : ((falling 1 3 - C (120:ℤ)).eval 0).natAbs = 120 := by
    norm_num [falling_succ,falling_zero]
  rwa [hv] at h

abbrev Six := (Fin 5 → ZMod 120) × ZMod 240 × ZMod 109440
abbrev Three := ZMod 2 × ZMod 912

theorem rank_three :
    Nonempty (criticalBlocks (Young.ranks 1) 1 3 (rising 1 3) ≃ₗ[ℤ] Three) := by
  have hd : Nonempty (criticalBlocks small 1 3 (rising 1 3) ≃ₗ[ℤ] Three) := by
    unfold criticalBlocks
    rw [show maxGap small 3 - 1 = 0 from by decide]
    exact ⟨LinearEquiv.prodUnique.trans lower_first.some⟩
  exact ⟨(small_eq (n := 3) (by decide) _).some.trans hd.some⟩

theorem rank_six :
    Nonempty (criticalBlocks (Young.ranks 1) 1 6 (falling 1 3) ≃ₗ[ℤ] Six) := by
  let E := fun i : Fin (maxGap small 6 - 1) =>
    Block (levelPoly small 1 6 (i.val+1)) (centered 1 6 (falling 1 3))
  have ha (i) (hi : i.val < 1) : Nonempty (E i ≃ₗ[ℤ] (Fin 3 → ZMod 120)) := by
    unfold E
    rw [show i.val = 0 from by omega]
    exact upper_second
  have hb (i) (hi : 1 ≤ i.val) : Nonempty (E i ≃ₗ[ℤ] ZMod 120) := by
    have : i.val < 3 := i.isLt
    exact upper_last (by omega) (by omega)
  obtain ⟨e⟩ := split_tail (a := 1) (b := 2) E _ _ (by decide) ha hb
  let t := e.trans (((LinearEquiv.piUnique ℤ _).prodCongr (LinearEquiv.refl _ _)).trans
    (splitFin (a := 3) (b := 2) fun _ => ZMod 120).symm)
  exact ⟨(small_eq (n := 6) (by decide) _).some.trans
    ((upper_first.some.prodCongr t).trans (LinearEquiv.prodComm ℤ _ _))⟩

end
end Critical.Examples
