import CritMain
import TowerGroupSmith
import TowerMultiplicity
import TowerWeightedSmith
import TowerNonabelian

/- Additional examples for the unit, boundary and weighted formulas. -/
namespace Critical.Review
open Virtual Examples Polynomial
open scoped Classical
noncomputable section

theorem S4_lower : Smith ((Standard.tower Unit).system.lowerMatrix 4 2) ![5,0] := by
  have h := two_rising.2.2.2
  unfold Standard.V at h
  rw [DualTower.laplacian_eq, twoRising, WordSum.single_poly, Walk.risingWord_poly] at h
  rw [System.lowerMatrix_eq _ (by decide)]
  exact h

def example4 := fallingSum (show 0 < 2 by decide) (show 2 ≤ 4 by decide)

theorem S4_group : Nonempty (K (Standard.V Unit example4) ≃ₗ[ℤ] ZMod 12 × ZMod 60) := by
  obtain ⟨_,_,_,_,e⟩ :=
    Standard.induced_permutation Unit (by decide : 0 < 2) (by decide : 2 ≤ 4)
      (by decide) S4_lower
  rw [unit_color, Young.ranks_small _ (by decide),
    show inducedIndex (Fintype.card Unit) 4 2 = 12 by decide] at e
  let d : inducedGroup 5 12 ![5,0] ≃ₗ[ℤ] ZMod 12 × ZMod 60 :=
    (LinearEquiv.piUnique ℤ (fun _ : Fin 1 => ZMod 12)).prodCongr
      (LinearEquiv.piUnique ℤ (fun i : Fin 1 => ZMod (12 * finiteFactors ![5,0] i)))
  exact ⟨e.some.trans d⟩

theorem S4_discrepancy :
    Nat.card (reportedGroup 5 12 1 ![5,0]) = 12 * Nat.card (K (Standard.V Unit example4)) ∧
    Nat.card (reportedGroup 5 12 1 ![5,0]) ≠ Nat.card (K (Standard.V Unit example4)) := by
  obtain ⟨h,h'⟩ :=
    Standard.reported_discrepancy Unit (by decide : 0 < 2) (by decide : 2 ≤ 4) (by decide) S4_lower
  rw [unit_color, Young.ranks_small _ (by decide), below, if_pos (by decide),
      Young.ranks_small _ (by decide)] at h h'
  exact ⟨h,h'.mpr ⟨rfl,rfl,Or.inr rfl⟩⟩

theorem S6_discrepancy :
    Nat.card (reportedGroup 11 120 1 lowerOrders) = 120 * Nat.card (K (Standard.V Unit upper)) ∧
    Nat.card (reportedGroup 11 120 1 lowerOrders) ≠ Nat.card (K (Standard.V Unit upper)) := by
  obtain ⟨h,h'⟩ :=
    Standard.reported_discrepancy Unit (by decide : 0 < 3) (by decide : 3 ≤ 6) (by decide) lower_orders
  rw [unit_color, Young.ranks_small _ (by decide), below, if_pos (by decide),
      Young.ranks_small _ (by decide)] at h h'
  exact ⟨h,h'.mpr ⟨rfl,rfl,Or.inl ⟨1,rfl⟩⟩⟩

theorem S6_table_gaps :
    ∀ i ≤ 6, gap (Young.ranks 1) i = [1,0,1,1,2,2,4].getD i 0 := by
  intro i hi
  cases i with
  | zero => simp [gap_at_zero]
  | succ i =>
    rw [gap_at_succ, Young.ranks_small _ (by omega), Young.ranks_small _ (by omega)]
    have hi' : i ≤ 5 := by omega
    interval_cases i <;> decide

theorem S6_table_roots :
    levels small 6 0 = {0,2,3,4,5,6} ∧ levels small 6 1 = {4,5,6} ∧
    levels small 6 2 = {6} ∧ levels small 6 3 = {6} ∧ maxGap small 6 = 4 := by decide

theorem S6_table_sizes :
    let M := Reading.matrices small 1 6 (falling 1 3)
    (M none).size = 2 ∧ (M (some ⟨0,by decide⟩)).size = 3 ∧
    (M (some ⟨1,by decide⟩)).size = 1 ∧ (M (some ⟨2,by decide⟩)).size = 1 := by
  dsimp only
  have h := shortRelation_size (falling_monic 1 3) (by simp) 1 6
  rw [falling_degree] at h
  have hu : (centered 1 6 (falling 1 3)).natDegree = 3 := by simp
  obtain ⟨_,h₁,h₂,h₃,_⟩ := S6_table_roots
  simp only [Reading.matrices, Reading.chooseMatrix, truncated_small (n := 6) (by decide) (by decide),
    h.1, h.2, falling_degree, hu, levelPoly_degree, h₁, h₂, h₃, true_and]
  norm_num [levelPoly_degree, h₁,h₂,h₃,h.2]

theorem weight_same_singular (n : ℕ) (Q : ℤ[X]) :
    Nonempty (Coker (aeval (Young.W ![2,16] n) Q) ≃ₗ[ℤ]
      Coker (aeval (Young.W ![8,14] n) Q)) := by
  apply Young.weighted_cokernel (d := ![2,16]) (e := ![8,14]) (by decide) (by decide)
  · decide
  · decide

theorem content_primitive_obstruction :
    ¬ ∀ n, PolynomialSmith (Young.W ![1,2] n) := by
  rw [Young.polynomial_smith_iff ![1,2] (by decide) (by decide)]
  decide

def longPath := Walk.risingWord (by decide : 1 ≤ 3)
theorem path_pos : 0 < longPath.downs := by rw [longPath,Walk.risingWord_downs]; decide

theorem overlong (H : Type) [Group H] [Fintype H] (hr : 1 < Fintype.card H)
    {b : ℕ} {s : Fin b → ℕ} (hs : Smith (laplacian (Standard.V H
      (WordSum.single longPath path_pos))) s) : unitCount s = 0 := by
  have h := (Standard.tower H).single_units hr longPath path_pos hs
  rw [longPath, Walk.risingWord_downs, below, if_neg (by decide)] at h
  exact h

end
end Critical.Review
