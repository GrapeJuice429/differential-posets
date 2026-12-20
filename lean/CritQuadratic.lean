import CritCompanion

/-!
# Quadratic blocks

For distinct integral roots `a,b`, the basis `1, X-a` gives a lower
triangular matrix. We derive the integer divided difference by polynomial
division and read the two Smith orders from the gcd and determinant.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset Matrix

variable {a b : ℤ} {P Q : ℤ[X]}

theorem eval_difference (P : ℤ[X]) (a : ℤ) : X - C a ∣ P - C (P.eval a) :=
  dvd_iff_isRoot.mpr (by simp [IsRoot])

theorem linear_block (P : ℤ[X]) (a : ℤ) :
    Nonempty (Block (X-C a) P ≃ₗ[ℤ] ZMod (P.eval a).natAbs) := by
  let f := (cls (X-C a) P).comp C.toAddMonoidHom.toIntLinearMap
  let q := (Int.castAddHom (ZMod (P.eval a).natAbs)).toIntLinearMap
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨t,rfl⟩ := cls_surjective _ _ x
    refine ⟨t.eval a,Eq.symm (cls_eq.mpr ?_)⟩
    obtain ⟨u,hu⟩ := eval_difference t a
    exact ⟨u,0,by rw [mul_zero,add_zero]; exact hu⟩
  have hk : LinearMap.ker f = LinearMap.ker q := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change cls (X-C a) P (C x) = 0 ↔ (x : ZMod (P.eval a).natAbs) = 0
    rw [cls_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natAbs_dvd]
    constructor
    · rintro ⟨u,v,he⟩
      have h := congrArg (Polynomial.eval a) he
      simp only [eval_C,eval_add,eval_mul,eval_sub,eval_X,sub_self,zero_mul,zero_add] at h
      exact ⟨_,h⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,hu⟩ := eval_difference P a
      refine ⟨-(u * C v),C v,?_⟩
      rw [_root_.map_mul,mul_neg,← mul_assoc,← hu]
      ring
  exact ⟨(f.quotKerEquivOfSurjective hf).symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans
    (q.quotKerEquivOfSurjective ZMod.intCast_surjective))⟩

/-- The split quadratic. -/
def quadratic (a b : ℤ) : ℤ[X] := (X-C a) * (X-C b)

/-- Integer divided difference. -/
def slope (a b : ℤ) (P : ℤ[X]) := (P.eval a - P.eval b) / (a-b)

theorem slope_mul (h : a ≠ b) (P : ℤ[X]) :
    slope a b P * (a-b) = P.eval a - P.eval b := by
  obtain ⟨u,hu⟩ := eval_difference P b
  have he := congrArg (Polynomial.eval a) hu
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at he
  rw [slope,he,Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr h),mul_comm]

theorem quadratic_dvd (h : a ≠ b) (P : ℤ[X]) :
    quadratic a b ∣ P ↔ P.eval a = 0 ∧ P.eval b = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    simp [quadratic]
  · rintro ⟨ha,hb⟩
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from ha)
    rw [eval_mul,eval_sub,eval_X,eval_C] at hb
    have hq : q.IsRoot b := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr h.symm)
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hq)

theorem quadratic_eq (h : a ≠ b) (P Q : ℤ[X]) :
    AdjoinRoot.mk (quadratic a b) P = AdjoinRoot.mk (quadratic a b) Q ↔
      P.eval a = Q.eval a ∧ P.eval b = Q.eval b := by
  rw [AdjoinRoot.mk_eq_mk,quadratic_dvd h,eval_sub,eval_sub,sub_eq_zero,sub_eq_zero]

def quadraticMap (a b : ℤ) : (Fin 2 → ℤ) →ₗ[ℤ] AdjoinRoot (quadratic a b) :=
  (AdjoinRoot.mk (quadratic a b)).toAddMonoidHom.toIntLinearMap.comp
    ((LinearMap.proj 0).smulRight (1 : ℤ[X]) + (LinearMap.proj 1).smulRight (X-C a))

theorem quadraticMap_apply (a b : ℤ) (x : Fin 2 → ℤ) :
    quadraticMap a b x = AdjoinRoot.mk (quadratic a b) (C (x 0) + C (x 1) * (X-C a)) := by
  change AdjoinRoot.mk _ (x 0 • (1 : ℤ[X]) + x 1 • (X-C a)) = _
  rw [smul_eq_C_mul,smul_eq_C_mul,mul_one]

theorem quadraticMap_bijective (h : a ≠ b) : Function.Bijective (quadraticMap a b) := by
  constructor
  · intro x y he
    rw [quadraticMap_apply,quadraticMap_apply,quadratic_eq h] at he
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X,sub_self,mul_zero,add_zero] at he
    obtain ⟨h₀,h₁⟩ := he
    rw [h₀,add_right_inj] at h₁
    have he := mul_right_cancel₀ (sub_ne_zero.mpr h.symm) h₁
    exact funext (Fin.forall_fin_two.mpr ⟨h₀,he⟩)
  · intro z
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective z
    refine ⟨![P.eval a,slope a b P],?_⟩
    rw [quadraticMap_apply,quadratic_eq h]
    simp only [cons_val_zero,cons_val_one,eval_add,eval_C,eval_mul,eval_sub,eval_X,sub_self,
      mul_zero,add_zero,true_and]
    rw [← neg_sub a b,mul_neg,slope_mul h]
    abel

/-- Multiplication in the basis `1, X-a`. -/
def quadraticMatrix (a b : ℤ) (P : ℤ[X]) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![P.eval a,0; slope a b P,P.eval b]

theorem quadraticMatrix_apply (a b : ℤ) (P : ℤ[X]) (x : Fin 2 → ℤ) :
    (quadraticMatrix a b P).mulVecLin x =
      ![P.eval a * x 0, slope a b P * x 0 + P.eval b * x 1] := by
  funext i
  rw [Matrix.mulVecLin_apply]
  change (∑ j, quadraticMatrix a b P i j * x j) = _
  rw [Fin.sum_univ_two]
  revert i
  rw [Fin.forall_fin_two]
  simp [quadraticMatrix]

theorem quadratic_cokernel (h : a ≠ b) (P : ℤ[X]) :
    Nonempty (Coker (quadraticMatrix a b P).mulVecLin ≃ₗ[ℤ] Block P (quadratic a b)) := by
  let e := LinearEquiv.ofBijective _ (quadraticMap_bijective h)
  have he : ∀ x, e ((quadraticMatrix a b P).mulVecLin x) = blockAction (quadratic a b) P (e x) := by
    intro x
    change quadraticMap a b _ = blockAction _ _ (quadraticMap a b x)
    rw [quadraticMatrix_apply,quadraticMap_apply,blockAction_apply,quadraticMap_apply,
      ← _root_.map_mul,quadratic_eq h]
    simp only [cons_val_zero,cons_val_one,eval_mul,eval_add,eval_sub,eval_X,eval_C,sub_self,
      mul_zero,add_zero,true_and]
    have ha := slope_mul h P
    calc
      _ = P.eval a*x 0 - (slope a b P * (a-b)) * x 0 +
          P.eval b * x 1 * (b-a) := by ring
      _ = _ := by rw [ha]; ring
  exact ⟨(coker_of_equiv e he).some.trans
    ((block_cokernel _ _).some.trans (blockComm _ _))⟩

/-- First Smith order of a quadratic block. -/
def quadraticGcd (a b : ℤ) (P : ℤ[X]) :=
  Nat.gcd (P.eval a).natAbs (Nat.gcd (slope a b P).natAbs (P.eval b).natAbs)

/-- Second Smith order of a nonsingular quadratic block. -/
def quadraticSecond (a b : ℤ) (P : ℤ[X]) :=
  (P.eval a * P.eval b).natAbs / quadraticGcd a b P

theorem quadratic_det (a b : ℤ) (P : ℤ[X]) :
    (quadraticMatrix a b P).det = P.eval a * P.eval b := by
  rw [Matrix.det_fin_two]
  simp [quadraticMatrix]

theorem quadratic_smith {s : Fin 2 → ℕ} (hs : Smith (quadraticMatrix a b P).mulVecLin s)
    (ha : P.eval a ≠ 0) :
    s 0 = quadraticGcd a b P ∧ s 1 = quadraticSecond a b P := by
  have hd : ∀ d, d ∣ s 0 ↔ d ∣ quadraticGcd a b P := by
    intro d
    change d ∣ s ⟨0,by decide⟩ ↔ _
    rw [hs.dvd_first,matrix_dvd_iff,quadraticGcd,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
    simp [Fin.forall_fin_two,quadraticMatrix,Int.natCast_dvd]
  have he : s 0 = quadraticGcd a b P :=
    Nat.dvd_antisymm ((hd _).mp (dvd_refl _)) ((hd _).mpr (dvd_refl _))
  have hp := Nat.gcd_pos_of_pos_left (Nat.gcd (slope a b P).natAbs (P.eval b).natAbs)
    (Int.natAbs_pos.mpr ha)
  change 0 < quadraticGcd a b P at hp
  have hh := abs_det_card (quadraticMatrix a b P)
  rw [quadratic_det,Nat.card_congr hs.cokernel.some.toEquiv,Nat.card_pi,Fin.prod_univ_two,
    Nat.card_zmod,Nat.card_zmod,he] at hh
  exact ⟨he,by rw [quadraticSecond,hh,Nat.mul_div_cancel_left _ hp]⟩

theorem quadratic_block (h : a ≠ b) (ha : P.eval a ≠ 0) :
    Nonempty (Block P (quadratic a b) ≃ₗ[ℤ]
      ZMod (quadraticGcd a b P) × ZMod (quadraticSecond a b P)) := by
  obtain ⟨s,hs⟩ := matrix_smith (quadraticMatrix a b P)
  obtain ⟨h₀,h₁⟩ := quadratic_smith hs ha
  rw [← h₀,← h₁]
  exact ⟨(quadratic_cokernel h P).some.symm.trans
    (hs.cokernel.some.trans (LinearEquiv.piFinTwo ℤ (fun i => ZMod (s i))))⟩

variable {p : ℕ → ℕ} {r n : ℕ} {F : ℤ[X]}

theorem short_quadratic (h : centered r n F = quadratic ((r : ℤ)*n) b) :
    shortRelation r n F = X-C b := by
  rw [centered_factor,quadratic] at h
  exact mul_left_cancel₀ (X_sub_C_ne_zero _) h

/-- The closed formula for the entire critical group of a split quadratic. -/
theorem quadratic_critical (hp : p 0 = 1)
    (h : centered r n F = quadratic ((r : ℤ)*n) b)
    (hab : (r : ℤ)*n ≠ b) (hr : 0 < r) :
    Nonempty (criticalBlocks p r n F ≃ₗ[ℤ]
      ZMod ((shortPoly p r n).eval b).natAbs ×
      (∀ i : Fin (maxGap p n - 1),
        ZMod (quadraticGcd ((r : ℤ)*n) b (levelPoly p r n (i.val+1))) ×
        ZMod (quadraticSecond ((r : ℤ)*n) b (levelPoly p r n (i.val+1))))) := by
  have ha : ∀ i, (levelPoly p r n (i+1)).eval ((r : ℤ)*n) ≠ 0 := by
    intro i
    rw [levelPoly,Polynomial.eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_levels.mp hj
    have hne : j ≠ 0 := by
      intro he
      subst j
      simp [gap_at_zero,hp] at hj'
    rw [eval_sub,eval_X,eval_C,rootAt,← mul_sub,Nat.cast_sub hj,sub_sub_cancel]
    exact mul_ne_zero (Int.ofNat_ne_zero.mpr hr.ne') (Int.ofNat_ne_zero.mpr hne)
  unfold criticalBlocks
  rw [short_quadratic h,h]
  exact ⟨LinearEquiv.prodCongr ((blockComm _ _).trans (linear_block _ _).some)
    (LinearEquiv.piCongrRight fun i => (quadratic_block hab (ha (i.val))).some)⟩

end Critical
