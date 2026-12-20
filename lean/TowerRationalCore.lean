import TowerPencil

/-!
# Explicit Smith operations for a rank-one pencil

A change of coordinates separates the eigendirection from the kernel.
Two further changes combine the relatively prime entries `x - r` and `x`.
The construction works over a commutative ring whenever the pivot and
the eigenvalue are units.
-/

noncomputable section
namespace Critical.Pencil
open Polynomial
open scoped Classical Matrix

variable {R I : Type} [CommRing R] {a b : I}

/-- For distinct `a` and `b`, the two exceptional entries occupy those positions. -/
def rankOneFactor (a b : I) (x r : R) (i : I) : R :=
  if i = a then 1 else if i = b then x * (x - r) else x

theorem rankOneFactor_chain (a b : I) (x r : R) (i j : I) :
    rankOneFactor a b x r i ∣ rankOneFactor a b x r j ∨
    rankOneFactor a b x r j ∣ rankOneFactor a b x r i := by
  unfold rankOneFactor
  split_ifs <;> simp

theorem rankOneFactor_monic (a b : I) (r : R) (i : I) :
    (rankOneFactor a b X (C r) i).Monic := by
  unfold rankOneFactor
  split_ifs
  · exact monic_one
  · exact monic_X.mul (monic_X_sub_C _)
  exact monic_X

/-- Exactly the remaining `c - 2` entries are copies of `X`. -/
theorem rankOneFactor_middle [Fintype I] [IsDomain R] (hab : a ≠ b) (r : R) :
    Nat.card {i // rankOneFactor a b X (C r) i = X} = Fintype.card I - 2 := by
  have h₁ : (1 : R[X]) ≠ X := by
    intro h
    simpa using congrArg natDegree h
  have h₂ : (X : R[X]) * (X - C r) ≠ X := by
    intro h
    have e := congrArg natDegree h
    rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X] at e
    exact absurd e (by decide)
  have hs : (Finset.univ.filter fun i => rankOneFactor a b X (C r) i = X) =
      (Finset.univ.erase a).erase b := by
    ext i
    by_cases h : i = a <;> by_cases k : i = b <;>
      simp [h,k,rankOneFactor,hab,hab.symm,h₁,h₂]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,hs,Finset.card_erase_of_mem (by simp [hab.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Nat.sub_sub]

/-- Invertibility of `y ↦ y + f(y) w`, using a scalar inverse. -/
private theorem rankOne_change (f : (I → R) →ₗ[R] R) (w : I → R)
    (hu : IsUnit (1 + f w)) :
    ∃ E : (I → R) ≃ₗ[R] (I → R), ∀ y, E y = y + f y • w := by
  obtain ⟨t,ht⟩ := hu.exists_left_inv
  let E : (I → R) ≃ₗ[R] (I → R) :=
    { __ := LinearMap.id + f.smulRight w
      invFun := fun y => y - (t * f y) • w
      left_inv := by
        intro y
        change y + f y • w - (t * f (y + f y • w)) • w = y
        rw [_root_.map_add,map_smul,smul_eq_mul,
          show t * (f y + f y * f w) = f y by
            calc _ = t * (1 + f w) * f y := by ring
                 _ = _ := by rw [ht,one_mul]]
        rw [add_sub_cancel_right]
      right_inv := by
        intro y
        change y - (t * f y) • w + f (y - (t * f y) • w) • w = y
        rw [_root_.map_sub,map_smul,smul_eq_mul,
          show f y - t * f y * f w = t * f y by
            apply sub_eq_iff_eq_add.mpr
            calc f y = t * (1 + f w) * f y := by rw [ht,one_mul]
                 _ = _ := by ring]
        rw [sub_add_cancel] }
  exact ⟨E,fun _ => rfl⟩

variable [DecidableEq I]

/-- Replace one coordinate by a linear form with an invertible pivot. -/
private theorem replace_coordinate (a : I) (f : (I → R) →ₗ[R] R)
    (hu : IsUnit (f (Pi.single a 1))) :
    ∃ E : (I → R) ≃ₗ[R] (I → R), (∀ y, E y a = f y) ∧
      ∀ y i, i ≠ a → E y i = y i := by
  obtain ⟨E,hE⟩ := rankOne_change (f - LinearMap.proj a) (Pi.single a 1)
    (by simpa using hu)
  exact ⟨E,by intro y; simp [hE],by intro y i hi; simp [hE,Pi.single_eq_of_ne hi]⟩

/-- Split off the eigenline `R d`. In the new coordinates the first
coordinate is the linear form and `d` has no other components. -/
private theorem eigen_change (a : I) (f : (I → R) →ₗ[R] R) (d : I → R)
    (hu : IsUnit (f (Pi.single a 1))) (hr : IsUnit (f d)) :
    ∃ E : (I → R) ≃ₗ[R] (I → R), (∀ y, E y a = f y) ∧
      E d = f d • Pi.single a 1 := by
  obtain ⟨T,hT,_⟩ := replace_coordinate a f hu
  obtain ⟨t,ht⟩ := hr.exists_right_inv
  let w := (Pi.single a 1 : I → R) - t • T d
  have hw : w a = 0 := by simp [w,hT,mul_comm t,ht]
  obtain ⟨S,hS⟩ := rankOne_change (LinearMap.proj a) w (by simp [hw])
  refine ⟨T.trans S,?_,?_⟩
  · intro y
    simp [hS,hw,hT]
  rw [LinearEquiv.trans_apply,hS,LinearMap.proj_apply,hT]
  unfold w
  rw [smul_sub,← mul_smul,ht,one_smul,add_sub_cancel]

/-- On coordinates `a,b` apply the two-by-two matrix with rows
`(1,1)` and `(x,x-r)`. Its determinant is the unit `-r`. -/
private theorem pair_change (hab : a ≠ b) (x r : R) (hr : IsUnit r) :
    ∃ E : (I → R) ≃ₗ[R] (I → R), (∀ y, E y a = y a + y b) ∧
      (∀ y, E y b = x * y a + (x - r) * y b) ∧
      ∀ y i, i ≠ a → i ≠ b → E y i = y i := by
  let A : (I → R) →ₗ[R] R := LinearMap.proj a
  let B : (I → R) →ₗ[R] R := LinearMap.proj b
  obtain ⟨T,hT,hT'⟩ := replace_coordinate a (A + B)
    (by simp [A,B,Pi.single_eq_of_ne hab.symm])
  obtain ⟨S,hS,hS'⟩ := replace_coordinate b (x • A - r • B)
    (by simpa [A,B,Pi.single_eq_of_ne hab] using hr.neg)
  refine ⟨T.trans S,?_,?_,?_⟩
  · intro y
    rw [LinearEquiv.trans_apply,hS' _ _ hab,hT]
    rfl
  · intro y
    rw [LinearEquiv.trans_apply,hS]
    change x * T y a - r * T y b = _
    rw [hT,hT' _ _ hab.symm]
    change x * (y a + y b) - r * y b = _
    ring
  intro y i ha hb
  rw [LinearEquiv.trans_apply,hS' _ _ hb,hT' _ _ ha]

variable [Fintype I]

theorem rankOne_apply (x : R) (d y : I → R) :
    (x • (1 : Matrix I I R) - Matrix.vecMulVec d d) *ᵥ y = x • y - (d ⬝ᵥ y) • d := by
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
  congr 1
  funext i
  exact mul_comm (d i) (d ⬝ᵥ y)

/-- Invertible row and column operations giving the three types of Smith factors. -/
theorem rankOne_smith (hab : a ≠ b) (x r : R) (d : I → R)
    (ha : IsUnit (d a)) (he : d ⬝ᵥ d = r) (hr : IsUnit r) :
    ∃ U V : (I → R) ≃ₗ[R] (I → R), ∀ y i,
      U ((x • (1 : Matrix I I R) - Matrix.vecMulVec d d) *ᵥ y) i =
        rankOneFactor a b x r i * V y i := by
  let f : (I → R) →ₗ[R] R :=
    { toFun := (d ⬝ᵥ ·)
      map_add' := dotProduct_add d
      map_smul' := fun z y => dotProduct_smul z d y }
  obtain ⟨E,hE,hEd⟩ := eigen_change a f d
    (by change IsUnit (d ⬝ᵥ Pi.single a 1); rwa [dotProduct_single,mul_one])
    (by change IsUnit (d ⬝ᵥ d); rwa [he])
  have hd : E d = r • Pi.single a 1 := hEd.trans (by rw [← he]; rfl)
  obtain ⟨L,hLa,hLb,hL⟩ := pair_change hab x r hr
  obtain ⟨M,hMb,hMa,hM⟩ := pair_change hab.symm x r hr
  refine ⟨E.trans L,E.trans M,?_⟩
  intro y i
  let z := x • y - (d ⬝ᵥ y) • d
  have hz : E z = x • E y - E y a • (r • Pi.single a 1) := by
    unfold z
    rw [_root_.map_sub,map_smul,map_smul,hd,hE]
    rfl
  have hz₁ : E z a = (x - r) * E y a := by
    rw [hz,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      Pi.single_eq_same,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    ring
  have hz₂ (j : I) (hj : j ≠ a) : E z j = x * E y j := by
    simp [hz,Pi.single_eq_of_ne hj]
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,rankOne_apply]
  change L (E z) i = _
  by_cases hia : i = a
  · subst i
    rw [hLa,hMa,hz₁,hz₂ _ hab.symm,rankOneFactor,if_pos rfl,one_mul,add_comm]
  by_cases hib : i = b
  · subst i
    rw [hLb,hMb,hz₁,hz₂ _ hab.symm,rankOneFactor,if_neg hab.symm,if_pos rfl]
    ring
  rw [hL _ _ hia hib,hM _ _ hib hia,hz₂ _ hia,rankOneFactor,if_neg hia,if_neg hib]

end Critical.Pencil
