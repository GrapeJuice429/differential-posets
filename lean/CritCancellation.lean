import CritBlocks
import Mathlib.Tactic.Abel

/-!
# Cancelling a common root and counting finite blocks

We split off a free summand by evaluation at a common integer root. When
the second polynomial does not vanish at the root, a separate argument
counts the fibres of evaluation modulo its value. No separability hypothesis
on the roots of the first polynomial is required.
-/

noncomputable section
namespace Critical
open Polynomial Submodule Finset

/-- Class of a polynomial in the two-relation quotient. -/
def cls (P Q : ℤ[X]) : ℤ[X] →ₗ[ℤ] Block P Q :=
  (Ideal.Quotient.mkₐ ℤ (Ideal.span {P} ⊔ Ideal.span {Q} : Ideal ℤ[X])).toLinearMap

theorem cls_surjective (P Q : ℤ[X]) : Function.Surjective (cls P Q) :=
  Ideal.Quotient.mk_surjective

theorem cls_eq_zero {P Q f : ℤ[X]} :
    cls P Q f = 0 ↔ ∃ u v, f = P * u + Q * v := by
  rw [show cls P Q f = Submodule.Quotient.mk
    (p := (Ideal.span {P} ⊔ Ideal.span {Q} : Ideal ℤ[X])) f from rfl, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨u,v,rfl⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), rfl⟩

theorem cls_eq {P Q f g : ℤ[X]} :
    cls P Q f = cls P Q g ↔ ∃ u v, f - g = P * u + Q * v := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]

theorem cls_dvd_left {P Q f : ℤ[X]} (h : P ∣ f) : cls P Q f = 0 := by
  obtain ⟨u,rfl⟩ := h
  exact cls_eq_zero.mpr ⟨u,0,by rw [mul_zero, add_zero]⟩

theorem cls_dvd_right {P Q f : ℤ[X]} (h : Q ∣ f) : cls P Q f = 0 := by
  obtain ⟨u,rfl⟩ := h
  exact cls_eq_zero.mpr ⟨0,u,by rw [mul_zero, zero_add]⟩

/-- Multiplication by `T` descending to the given quotients. -/
def blockMul {P Q R S : ℤ[X]} (T : ℤ[X]) (h₁ : R ∣ T * P) (h₂ : S ∣ T * Q) :
    Block P Q →ₗ[ℤ] Block R S :=
  ((Ideal.span {P} ⊔ Ideal.span {Q} : Ideal ℤ[X]).restrictScalars ℤ).liftQ
    ((cls R S).comp (LinearMap.mul ℤ _ T)) (by
      intro f hf
      have h : cls P Q f = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hf
      obtain ⟨u,v,rfl⟩ := cls_eq_zero.mp h
      change cls R S (T * (P * u + Q * v)) = 0
      rw [mul_add, ← mul_assoc, ← mul_assoc, map_add,
        cls_dvd_left (dvd_mul_of_dvd_left h₁ _), cls_dvd_right (dvd_mul_of_dvd_left h₂ _), add_zero])

theorem blockMul_cls {P Q R S : ℤ[X]} (T : ℤ[X]) (h₁ : R ∣ T * P) (h₂ : S ∣ T * Q)
    (f : ℤ[X]) : blockMul T h₁ h₂ (cls P Q f) = cls R S (T * f) := rfl

/-- Multiplication by the common linear factor identifies the remaining
block with the kernel of evaluation, split by the constant polynomials. -/
theorem split_root (a : ℤ) (P Q : ℤ[X]) :
    Nonempty (Block ((X - C a) * P) ((X - C a) * Q) ≃ₗ[ℤ] ℤ × Block P Q) := by
  let L := X - C a
  let F := cls (L * P) (L * Q)
  let c : ℤ →ₗ[ℤ] ℤ[X] := C.toAddMonoidHom.toIntLinearMap
  let φ : ℤ × Block P Q →ₗ[ℤ] Block (L * P) (L * Q) :=
    (F.comp c).coprod (blockMul L (dvd_refl _) (dvd_refl _))
  have hφ : ∀ z f, φ (z, cls P Q f) = F (C z + L * f) := by
    intro z f
    rw [map_add]
    rfl
  have hi : Function.Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨z,x⟩ hx
    obtain ⟨f,rfl⟩ := cls_surjective P Q x
    rw [hφ] at hx
    obtain ⟨u,v,he⟩ := cls_eq_zero.mp hx
    have hz := congrArg (Polynomial.eval a) he
    simp only [L,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at hz
    subst z
    rw [map_zero, zero_add, mul_assoc, mul_assoc, ← mul_add] at he
    exact Prod.ext rfl (cls_eq_zero.mpr ⟨u,v,mul_left_cancel₀ (X_sub_C_ne_zero a) he⟩)
  have hs : Function.Surjective φ := by
    intro x
    obtain ⟨f,rfl⟩ := cls_surjective _ _ x
    refine ⟨(f.eval a, cls P Q (f /ₘ L)), ?_⟩
    rw [hφ, show C (f.eval a) = f %ₘ L from (modByMonic_X_sub_C_eq_C_eval f a).symm,
      modByMonic_add_div f (monic_X_sub_C a)]
  exact ⟨(LinearEquiv.ofBijective φ ⟨hi,hs⟩).symm⟩

/-- Interchanging the two polynomial relations changes no invariant factors. -/
def blockComm (P Q : ℤ[X]) : Block P Q ≃ₗ[ℤ] Block Q P :=
  (Ideal.quotEquivOfEq (sup_comm (Ideal.span {P}) (Ideal.span {Q}))).toAddEquiv.toIntLinearEquiv

theorem block_one (Q : ℤ[X]) : Subsingleton (Block 1 Q) := by
  have h : ∀ x : Block 1 Q, x = 0 := by
    intro x
    obtain ⟨f,rfl⟩ := cls_surjective _ _ x
    exact cls_dvd_left (one_dvd _)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- For a noncommon root we count fibres, without asserting they split additively. -/
theorem block_card_step (a : ℤ) (P Q : ℤ[X]) (hq : Q.eval a ≠ 0) :
    Nat.card (Block ((X - C a) * P) Q) = (Q.eval a).natAbs * Nat.card (Block P Q) := by
  let L := X - C a
  let F := cls (L * P) Q
  let m := (Q.eval a).natAbs
  choose z hz using (ZMod.intCast_surjective (n := m))
  let j : Block P Q →ₗ[ℤ] Block (L * P) Q := blockMul L (dvd_refl _) (dvd_mul_left _ _)
  let φ : ZMod m × Block P Q → Block (L * P) Q := fun x => F (C (z x.1)) + j x.2
  have hφ : ∀ t f, φ (t, cls P Q f) = F (C (z t) + L * f) := by
    intro t f
    rw [map_add]
    rfl
  have hj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨f,rfl⟩ := cls_surjective _ _ x
    change F (L * f) = 0 at hx
    obtain ⟨u,v,he⟩ := cls_eq_zero.mp hx
    have hv := congrArg (Polynomial.eval a) he
    simp only [L,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_add] at hv
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show v.IsRoot a from
      (mul_eq_zero.mp hv.symm).resolve_left hq)
    rw [hg, mul_assoc, mul_left_comm Q, ← mul_add] at he
    exact cls_eq_zero.mpr ⟨u,g,mul_left_cancel₀ (X_sub_C_ne_zero a) he⟩
  have hi : Function.Injective φ := by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    obtain ⟨f,rfl⟩ := cls_surjective _ _ x
    obtain ⟨g,rfl⟩ := cls_surjective _ _ y
    have he := h
    rw [hφ,hφ] at he
    obtain ⟨u,v,heq⟩ := cls_eq.mp he
    have hst := congrArg (Polynomial.eval a) heq
    simp only [L,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_add,add_zero] at hst
    have hdiv : (m : ℤ) ∣ z s - z t := Int.natAbs_dvd.mpr ⟨v.eval a,hst⟩
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
    rw [Int.cast_sub,hz,hz,sub_eq_zero] at hcast
    subst t
    exact Prod.ext rfl (hj (add_left_cancel h))
  have hs : Function.Surjective φ := by
    intro x
    obtain ⟨f,rfl⟩ := cls_surjective _ _ x
    let t : ZMod m := ((f.eval a : ℤ) : ZMod m)
    have hcast : ((↑(f.eval a - z t) : ZMod m)) = 0 := by rw [Int.cast_sub,hz]; exact sub_self t
    have hdvd : Q.eval a ∣ f.eval a - z t := Int.natAbs_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast)
    obtain ⟨k,hk⟩ := hdvd
    have hroot : (f - C (z t) - Q * C k).IsRoot a := by
      change (f - C (z t) - Q * C k).eval a = 0
      rw [eval_sub, eval_sub, eval_C, eval_mul, eval_C, hk, sub_self]
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hroot
    refine ⟨(t,cls P Q g), ?_⟩
    rw [hφ]
    apply Eq.symm
    apply cls_eq.mpr
    refine ⟨0,C k, ?_⟩
    rw [mul_zero, zero_add, show L * g = _ from hg.symm]
    abel
  have he := Nat.card_congr (Equiv.ofBijective φ ⟨hi,hs⟩)
  rw [Nat.card_prod, Nat.card_zmod] at he
  exact he.symm

/-- Order of a split polynomial block, with repeated roots allowed. -/
theorem block_card {ι : Type} (s : Finset ι) (a : ι → ℤ) (Q : ℤ[X])
    (h : ∀ i ∈ s, Q.eval (a i) ≠ 0) :
    Nat.card (Block (∏ i ∈ s, (X - C (a i))) Q) = ∏ i ∈ s, (Q.eval (a i)).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    letI := block_one Q
    rw [prod_empty,prod_empty,Nat.card_unique]
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,block_card_step _ _ _ (h _ (mem_insert_self _ _)),
      ih (fun j hj => h j (mem_insert_of_mem hj))]

theorem block_finite {ι : Type} (s : Finset ι) (a : ι → ℤ) (Q : ℤ[X])
    (h : ∀ i ∈ s, Q.eval (a i) ≠ 0) :
    Finite (Block (∏ i ∈ s, (X - C (a i))) Q) := by
  apply (Nat.card_pos_iff.mp _).2
  rw [block_card s a Q h]
  exact Finset.prod_pos fun i hi => Int.natAbs_pos.mpr (h i hi)

end Critical
