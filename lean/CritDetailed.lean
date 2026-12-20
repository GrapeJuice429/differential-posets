import CritMain
import TowerWordAction

/- Additional review of the actual integer presentations for the rank-six table. -/
namespace Critical.Review
open Examples Reading Polynomial
open scoped Classical
noncomputable section

theorem prime_roots6 (a : ℕ) : levels (Young.ranks 1) 6 a = levels small 6 a := by
  apply Finset.filter_congr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : gap (Young.ranks 1) j = gap small j := by
    cases j with
    | zero => exact Young.ranks_zero 1
    | succ j => rw [gap_at_succ, gap_at_succ, Young.ranks_small _ (by omega), Young.ranks_small _ (by omega)]; rfl
  rw [he]

theorem roots6 :
    (levels (Young.ranks 1) 6 0).image (rootAt 1 6) = {0,1,2,3,4,6} ∧
    (levels (Young.ranks 1) 6 1).image (rootAt 1 6) = {0,1,2} ∧
    (levels (Young.ranks 1) 6 2).image (rootAt 1 6) = {0} ∧
    (levels (Young.ranks 1) 6 3).image (rootAt 1 6) = {0} := by
  simp only [prime_roots6]
  decide

theorem chosen_smith (A : Data) {k : ℕ} (hk : A.size = k) {d : Fin k → ℕ}
    (hd : DivChain d) (he : Nonempty (A.group ≃ₗ[ℤ] Invariants d)) :
    Smith A.matrix.mulVecLin d := by
  subst k
  obtain ⟨t,ht⟩ := matrix_smith A.matrix
  have h := ht.chain.unique hd (ht.cokernel.some.symm.trans he.some)
  rwa [← h]

def firstPresentation := chooseMatrix (shortPoly (Young.ranks 1) 1 6)
  (shortRelation 1 6 (falling 1 3))
def laterPresentation (a : ℕ) := chooseMatrix (levelPoly (Young.ranks 1) 1 6 a)
  (centered 1 6 (falling 1 3))

theorem firstSmith6 : Smith firstPresentation.matrix.mulVecLin ![240,109440] := by
  have hs : shortPoly (Young.ranks 1) 1 6 = shortPoly small 1 6 := by
    simp only [shortPoly,prime_roots6]
  apply chosen_smith
  · obtain ⟨h,h'⟩ := shortRelation_size (falling_monic 1 3) (by simp) 1 6
    rw [falling_degree] at h'
    unfold firstPresentation chooseMatrix
    rw [hs,truncated_small (by decide) (by decide), if_pos ⟨h, by rw [h',falling_degree]; decide⟩]
    exact h'
  · unfold DivChain; decide
  · unfold firstPresentation
    rw [hs]
    let e := (choice_group (shortPoly_monic small 1 6) (shortRelation 1 6 (falling 1 3))).some
    exact ⟨e.trans (upper_first.some.trans
      (LinearEquiv.piFinTwo ℤ (fun i => ZMod ((![240,109440] : Fin 2 → ℕ) i))).symm)⟩

theorem secondSmith6 : Smith (laterPresentation 1).matrix.mulVecLin (fun _ : Fin 3 => 120) := by
  have hs : levelPoly (Young.ranks 1) 1 6 1 = levelPoly small 1 6 1 := by
    simp only [levelPoly,prime_roots6]
  apply chosen_smith
  · have h : (levelPoly small 1 6 1).natDegree = 3 := by rw [levelPoly_degree]; decide
    have h' : (centered 1 6 (falling 1 3)).natDegree = 3 := by simp
    unfold laterPresentation chooseMatrix
    rw [hs, if_neg (by rw [h,h']; simp)]
    exact h
  · exact fun _ _ _ => dvd_refl _
  · unfold laterPresentation
    rw [hs]
    let e := (choice_group (levelPoly_monic small 1 6 1) (centered 1 6 (falling 1 3))).some
    exact ⟨e.trans upper_second.some⟩

theorem lastSmith6 (a : ℕ) (ha : 2 ≤ a) (hb : a ≤ 3) :
    Smith (laterPresentation a).matrix.mulVecLin (fun _ : Fin 1 => 120) := by
  have hs : levelPoly (Young.ranks 1) 1 6 a = levelPoly small 1 6 a := by
    simp only [levelPoly,prime_roots6]
  apply chosen_smith
  · have h : (levelPoly small 1 6 a).natDegree = 1 := by rw [levelPoly_degree]; interval_cases a <;> decide
    have h' : (centered 1 6 (falling 1 3)).natDegree = 3 := by simp
    unfold laterPresentation chooseMatrix
    rw [hs, if_neg (by rw [h,h']; simp)]
    exact h
  · exact fun _ _ _ => dvd_refl _
  · unfold laterPresentation
    rw [hs]
    let e := (choice_group (levelPoly_monic small 1 6 a) (centered 1 6 (falling 1 3))).some
    exact ⟨e.trans ((upper_last ha hb).some.trans
      (LinearEquiv.piUnique ℤ (fun _ : Fin 1 => ZMod 120)).symm)⟩

end
end Critical.Review

namespace Critical
open Module

/-- The quotient L/dL is explicitly the claimed power of the cyclic group. -/
theorem product_mod_factors {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Free ℤ B] [Module.Finite ℤ B] {X : A →ₗ[ℤ] B} {Y : B →ₗ[ℤ] A}
    (hx : ∃ L : B →ₗ[ℤ] A, L.comp X = LinearMap.id) (hy : Function.Surjective Y) (d : ℕ) :
    Nonempty (ModN (Coker (productMap X Y d)) d ≃ₗ[ℤ]
      (Fin (finrank ℤ B - finrank ℤ A) → ZMod d)) := by
  letI := split_free hx
  have he : Nonempty (ModN ℤ d ≃ₗ[ℤ] ZMod d) := by
    have he := mod_zmod d 0
    rw [Nat.gcd_zero_right] at he
    exact he
  rw [← complement_size (split_injective hx),Nat.add_sub_cancel]
  let e := (product_mod X hy d).some
  let f := modEquiv (finBasis ℤ (Complement X)).equivFun d
  exact ⟨e.trans (f.trans ((modPi (fun _ : Fin (finrank ℤ (Complement X)) => ℤ) d).trans
    (LinearEquiv.piCongrRight fun _ => he.some)))⟩

end Critical
