import CritExamplesSquare
import CritExamplesInduced
import CritTower

/-!
# Worked examples for the representation critical group

Use the standard tower with the trivial group for the symmetric groups.
The order-32 calculation applies to every base group of that order with
eleven classes.
-/

namespace Critical.Examples
open Polynomial Gaetz Virtual
open scoped Classical
noncomputable section

theorem unit_color : Nat.card (ConjClasses Unit) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩,⟨ConjClasses.mk ()⟩⟩
  intro x y
  obtain ⟨a,rfl⟩ := ConjClasses.mk_surjective x
  obtain ⟨b,rfl⟩ := ConjClasses.mk_surjective y
  exact congrArg ConjClasses.mk (Subsingleton.elim a b)

theorem unit_ranks :
    ranks (fun n => Virtual (Wreath Unit n)) = Young.ranks 1 := by
  rw [(Standard.tower Unit).ranks_eq,Standard.colors,unit_color]

theorem unit_group {n : ℕ} (p : WordSum n) :
    Nonempty (K (Standard.V Unit p) ≃ₗ[ℤ] criticalBlocks (Young.ranks 1) 1 n (p.poly 1)) := by
  have he := Standard.critical_group Unit p
  rwa [unit_color, Fintype.card_unit] at he

def squareSum (n : ℕ) : WordSum (n+1) :=
  WordSum.single (Walk.up (Walk.down (Walk.up (Walk.down Walk.done)))) (by simp [Walk.downs])

theorem squareSum_poly (n r : ℕ) : (squareSum n).poly r = X^2 := by
  simp [squareSum,WordSum.single_poly,Walk.poly,pow_two]

theorem seven_group :
    Nonempty (K (Standard.V Unit (squareSum 6)) ≃ₗ[ℤ] Seven) := by
  have he := unit_group (squareSum 6)
  rw [squareSum_poly] at he
  exact ⟨he.some.trans rank_seven.some⟩

theorem seven_units {b : ℕ} {t : Fin b → ℕ}
    (h : Smith (laplacian (Standard.V Unit (squareSum 6))) t) : unitCount t = 9 := by
  have hb : ranks (fun n => Virtual (Wreath Unit n)) 7 = b := h.diagonal.rank
  rw [unit_ranks,Young.ranks_small _ (by decide)] at hb
  change 15 = b at hb
  subst b
  exact nine_units h ((Standard.full_cokernel Unit _).some.trans
    ((LinearEquiv.refl _ _).prodCongr seven_group.some))

theorem group_thirty_two (H : Type) [Group H] [Fintype H]
    (hr : Fintype.card H = 32) (hc : Nat.card (ConjClasses H) = 11) :
    Nonempty (K (Standard.V H (squareSum 1)) ≃ₗ[ℤ] ThirtyTwo) := by
  have he := Standard.critical_group H (squareSum 1)
  rw [hr,hc,squareSum_poly] at he
  exact ⟨he.some.trans order_thirty_two.some⟩

def lower : WordSum 3 :=
  WordSum.single (Walk.risingWord (by decide : 3 ≤ 6))
    (by rw [Walk.risingWord_downs]; decide)

def upper : WordSum 6 := fallingSum (by decide : 0 < 3) (by decide)

theorem lower_poly (r : ℕ) : lower.poly r = rising r 3 := by
  rw [lower,WordSum.single_poly,Walk.risingWord_poly]

theorem three_group : Nonempty (K (Standard.V Unit lower) ≃ₗ[ℤ] Three) := by
  have he := unit_group lower
  rw [lower_poly] at he
  exact ⟨he.some.trans rank_three.some⟩

theorem six_group : Nonempty (K (Standard.V Unit upper) ≃ₗ[ℤ] Six) := by
  have he := unit_group upper
  rw [upper,fallingSum_poly] at he
  exact ⟨he.some.trans rank_six.some⟩

theorem six_dimension : dimension (Standard.V Unit upper) = 120 := by
  rw [Standard.dimension_eq,upper,fallingSum_poly,Fintype.card_unit]
  norm_num [falling_succ,falling_zero]

def lowerOrders : Fin 3 → ℕ := ![2,912,0]

theorem lower_orders :
    Smith ((Standard.tower Unit).system.lowerMatrix 6 3) lowerOrders := by
  have h := smith_exists (laplacian (Standard.V Unit lower))
  have hr : Module.finrank ℤ (Virtual (Wreath Unit 3)) = 3 := by
    change ranks (fun n => Virtual (Wreath Unit n)) 3 = 3
    rw [unit_ranks, Young.ranks_small _ (by decide)]
    rfl
  rw [hr] at h
  obtain ⟨s,hs⟩ := h
  let e := (Standard.full_cokernel Unit lower).some.trans
    ((LinearEquiv.refl _ _).prodCongr three_group.some)
  have ht : DivChain lowerOrders := by unfold DivChain; decide
  have he : Nonempty (Invariants lowerOrders ≃ₗ[ℤ] ℤ × Three) := by
    obtain ⟨f⟩ := invariants_split lowerOrders ![2,912] ![0] rfl (by decide) (by decide)
    exact ⟨f.trans (((LinearEquiv.piFinTwo _ _).prodCongr
      (LinearEquiv.piUnique _ _)).trans (LinearEquiv.prodComm ℤ _ _))⟩
  have heq : s = lowerOrders := hs.chain.unique ht
    (hs.cokernel.some.symm.trans (e.trans he.some.symm))
  rw [heq] at hs
  unfold Standard.V at hs
  rw [DualTower.laplacian_eq,lower_poly] at hs
  rw [System.lowerMatrix_eq _ (by decide)]
  exact hs

theorem lower_units : unitCount lowerOrders = 0 := by decide

/-- Derive the upper group a second way using the lower Smith data. -/
theorem six_from_lower : Nonempty (K (Standard.V Unit upper) ≃ₗ[ℤ] Six) := by
  obtain ⟨_,_,_,_,he⟩ :=
    Standard.induced_permutation Unit (by decide : 0 < 3) (by decide : 3 ≤ 6)
      (by decide) lower_orders
  rw [unit_color, Young.ranks_small _ (by decide),
    show inducedIndex (Fintype.card Unit) 6 3 = 120 by decide] at he
  let e : inducedGroup 11 120 lowerOrders ≃ₗ[ℤ] Six :=
    (LinearEquiv.refl _ _).prodCongr (LinearEquiv.piFinTwo _ _)
  exact ⟨he.some.trans e⟩

end
end Critical.Examples
