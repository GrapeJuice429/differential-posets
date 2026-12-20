import CritExamplesBase

/-!
# The two examples for the quadratic word UDUD

The rank-seven computation has five nontrivial cyclic factors. The
order-32 example compresses repeated levels before combining the orders.
-/

namespace Critical.Examples
open Polynomial Finset
open LinearEquiv
noncomputable section

def rawSeven : Fin 5 → ℕ := ![665280,60,70560,2352,2352]
def ordersSeven : Fin 5 → ℕ := ![12,336,11760,70560,4656960]

theorem combine_seven : Nonempty (Invariants rawSeven ≃ₗ[ℤ] Invariants ordersSeven) := by
  let s₁ := ![60,665280,70560,2352,2352]
  let s₂ := ![12,665280,70560,11760,2352]
  let s₃ := ![12,10080,4656960,11760,2352]
  let s₄ := ![12,1680,4656960,70560,2352]
  let s₅ := ![12,336,4656960,70560,11760]
  let s₆ := ![12,336,70560,4656960,11760]
  let s₇ := ![12,336,11760,4656960,70560]
  obtain ⟨a⟩ := gcd_step rawSeven s₁ 0 1 (by decide) (by decide) (by decide)
  obtain ⟨b⟩ := gcd_step s₁ s₂ 0 3 (by decide) (by decide) (by decide)
  obtain ⟨c⟩ := gcd_step s₂ s₃ 1 2 (by decide) (by decide) (by decide)
  obtain ⟨d⟩ := gcd_step s₃ s₄ 1 3 (by decide) (by decide) (by decide)
  obtain ⟨e⟩ := gcd_step s₄ s₅ 1 4 (by decide) (by decide) (by decide)
  obtain ⟨f⟩ := gcd_step s₅ s₆ 2 3 (by decide) (by decide) (by decide)
  obtain ⟨g⟩ := gcd_step s₆ s₇ 2 4 (by decide) (by decide) (by decide)
  obtain ⟨h⟩ := gcd_step s₇ ordersSeven 3 4 (by decide) (by decide) (by decide)
  exact ⟨((((((a.trans b).trans c).trans d).trans e).trans f).trans g).trans h⟩

def first (s : Fin (n+1) → ℕ) :
    Invariants s ≃ₗ[ℤ] ZMod (s 0) × Invariants (fun i : Fin n => s i.succ) :=
  splitFirst (fun i => ZMod (s i))

def five (s : Fin 5 → ℕ) :
    Invariants s ≃ₗ[ℤ] ZMod (s 0) × ZMod (s 1) × ZMod (s 2) × ZMod (s 3) × ZMod (s 4) :=
  (first s).trans ((LinearEquiv.refl _ _).prodCongr
    ((first _).trans ((LinearEquiv.refl _ _).prodCongr
      ((first _).trans ((LinearEquiv.refl _ _).prodCongr (piFinTwo _ _))))))

theorem seven_tail :
    Nonempty ((∀ i : Fin (maxGap small 7 - 1), pairGroup 1 7 (levels small 7 (i.val+1))) ≃ₗ[ℤ]
      ZMod 60 × ZMod 70560 × ZMod 2352 × ZMod 2352) := by
  let E := fun i : Fin (maxGap small 7 - 1) => pairGroup 1 7 (levels small 7 (i.val+1))
  have h₁ (i) (hi : i.val < 1) : Nonempty (E i ≃ₗ[ℤ] ZMod 60 × ZMod 70560) := by
    have he : i.val = 0 := by omega
    unfold E
    rw [he]
    exact pair_eq (by decide) (by decide)
  have h₂ (i) (hi : 1 ≤ i.val) : Nonempty (E i ≃ₗ[ℤ] ZMod 2352) := by
    have hi' : i.val < 3 := i.isLt
    unfold E
    interval_cases i.val <;> exact pair_unit (by decide) (by decide)
  obtain ⟨e⟩ := split_tail (a := 1) (b := 2) E _ _ (by decide) h₁ h₂
  exact ⟨e.trans ((LinearEquiv.prodCongr (piUnique ℤ _) (piFinTwo ℤ _)).trans
    (prodAssoc _ _ _ _))⟩

abbrev Seven := ZMod 12 × ZMod 336 × ZMod 11760 × ZMod 70560 × ZMod 4656960

theorem rank_seven :
    Nonempty (criticalBlocks (Young.ranks 1) 1 7 (X^2) ≃ₗ[ℤ] Seven) := by
  obtain ⟨e⟩ := square (p := small) (r := 1) (n := 7) rfl (by decide) (by decide)
  have h : (evalLevels 1 7 ((levels small 7 0).erase 0) (-(((1:ℕ):ℤ)*((7:ℕ):ℤ)))).natAbs = 665280 :=
    by decide
  rw [h] at e
  exact ⟨(small_eq (n := 7) le_rfl _).some.trans (e.trans
    (((LinearEquiv.refl _ _).prodCongr seven_tail.some).trans
    ((five rawSeven).symm.trans (combine_seven.some.trans (five ordersSeven)))))⟩

theorem nine_units {A : Type} [AddCommGroup A] {T : Module.End ℤ A} {s : Fin 15 → ℕ}
    (hs : Smith T s) (e : Coker T ≃ₗ[ℤ] ℤ × Seven) : unitCount s = 9 := by
  let t := ![12,336,11760,70560,4656960,0]
  have ht : DivChain t := by unfold DivChain; decide
  have hu : unitCount t = 0 := by decide
  obtain ⟨d⟩ := invariants_split t ordersSeven ![0] rfl (by decide) (by decide)
  let a : Invariants t ≃ₗ[ℤ] ℤ × Seven := d.trans
    (((five ordersSeven).prodCongr (piUnique ℤ _)).trans (prodComm ℤ _ _))
  have he := nonunits_equiv hs.chain ht (hs.cokernel.some.symm.trans (e.trans a.symm))
  omega

theorem eleven_tail :
    Nonempty ((∀ i : Fin (maxGap eleven 2 - 1), pairGroup 32 2 (levels eleven 2 (i.val+1))) ≃ₗ[ℤ]
      (Fin 9 → ZMod 32 × ZMod 393216) × (Fin 56 → ZMod 4096)) := by
  apply split_tail
  · decide
  · intro i hi
    have he : levels eleven 2 (i.val+1) = {1,2} := by
      ext j
      rw [mem_levels, mem_insert, mem_singleton]
      by_cases hj : j ≤ 2
      · interval_cases j <;> norm_num [gap_at_zero, gap_at_succ, eleven] <;> omega
      · omega
    rw [he]
    exact pair_eq (by decide) (by decide)
  · intro i hi
    have hi' : i.val < 65 := i.isLt
    have he : levels eleven 2 (i.val+1) = {2} := by
      ext j
      rw [mem_levels, mem_singleton]
      by_cases hj : j ≤ 2
      · interval_cases j <;> norm_num [gap_at_zero, gap_at_succ, eleven] <;> omega
      · omega
    rw [he]
    exact pair_unit (by decide) (by decide)

abbrev Paired := (Fin 9 → ZMod 32 × ZMod 393216) × (ZMod 4096 × (Fin 55 → ZMod 4096))

abbrev Fixed := (Fin 9 → ZMod 32) × (Fin 55 → ZMod 4096) × (Fin 9 → ZMod 393216)

def collect : (ZMod 6144 × Paired) ≃ₗ[ℤ] (ZMod 6144 × ZMod 4096) × Fixed where
  toFun x := ((x.1,x.2.2.1), (fun i => (x.2.1 i).1), x.2.2.2, (fun i => (x.2.1 i).2))
  invFun x := (x.1.1, (fun i => (x.2.1 i, x.2.2.2 i)), x.1.2, x.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev ThirtyTwo := (Fin 9 → ZMod 32) × ZMod 2048 ×
  (Fin 55 → ZMod 4096) × ZMod 12288 × (Fin 9 → ZMod 393216)

def distribute : ((ZMod 2048 × ZMod 12288) × Fixed) ≃ₗ[ℤ] ThirtyTwo where
  toFun x := (x.2.1, x.1.1, x.2.2.1, x.1.2, x.2.2.2)
  invFun x := ((x.2.1, x.2.2.2.1), x.1, x.2.2.1, x.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem order_thirty_two :
    Nonempty (criticalBlocks (Young.ranks 11) 32 2 (X^2) ≃ₗ[ℤ] ThirtyTwo) := by
  obtain ⟨e⟩ := square (p := eleven) (r := 32) (n := 2) rfl (by decide) (by decide)
  have h : (evalLevels 32 2 ((levels eleven 2 0).erase 0)
    (-(((32:ℕ):ℤ)*((2:ℕ):ℤ)))).natAbs = 6144 := by decide
  rw [h] at e
  let a := eleven_tail.some.trans ((LinearEquiv.refl _ _).prodCongr
    (splitFirst (k := 55) fun _ => ZMod 4096))
  let b := pair_gcd 6144 4096 2048 12288 (by decide) (by decide) (by decide)
  exact ⟨(eleven_eq _).some.trans (e.trans (((LinearEquiv.refl _ _).prodCongr a).trans
    (collect.trans ((b.some.prodCongr (LinearEquiv.refl _ _)).trans distribute))))⟩

end
end Critical.Examples
