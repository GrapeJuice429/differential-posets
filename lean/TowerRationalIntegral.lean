import TowerRationalCore
import TowerObstruction

/-!
# Uniqueness of integral factors of a rank-one pencil

For `A = X I - d dᵀ` the identity `A ((X-r) I + d dᵀ) = X (X-r) I`
bounds every diagonal entry by divisibility. Over `ℚ`, the image at zero
and the kernel at `r` are one-dimensional. The corresponding identities
over `ℤ` determine which linear factors occur in each entry.
-/

noncomputable section
namespace Critical.Pencil
open Polynomial
open scoped Classical Matrix

variable {I J : Type} [Fintype I]
  {d : I → ℤ[X]} {r : ℤ} {P : J → ℤ[X]}

private theorem eval_image_zero (L : (I → ℤ[X]) →ₗ[ℤ[X]] (J → ℤ[X]))
    {y : I → ℤ[X]} (h : ∀ i, (y i).eval r = 0) (j : J) : (L y j).eval r = 0 :=
  zero_dvd_iff.mp (divisibility L (evalRingHom r) 0 y
    (fun i => zero_dvd_iff.mpr (h i)) j)

private theorem associated_sign {p q : ℤ[X]} (h : Associated q p) :
    p = q ∨ p = -q := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨z,hz,he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hu,← he]
  rcases Int.isUnit_iff.mp hz with rfl|rfl <;> simp

variable (U V : (I → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X]))
  (hUV : ∀ y j, U ((X : ℤ[X]) • y - (d ⬝ᵥ y) • d) j = P j * V y j)
include hUV

private theorem factor_divides (he : d ⬝ᵥ d = C r) (j : J) :
    P j ∣ X * (X - C r) := by
  obtain ⟨z,hz⟩ := U.surjective (Pi.single j 1)
  let y := (X - C r) • z + (d ⬝ᵥ z) • d
  have hy : d ⬝ᵥ y = X * (d ⬝ᵥ z) := by
    unfold y
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,he,smul_eq_mul,smul_eq_mul]
    ring
  refine ⟨V y j,?_⟩
  rw [← hUV,hy]
  unfold y
  rw [smul_add,← mul_smul,← mul_smul,add_sub_cancel_right,map_smul,hz,Pi.smul_apply,
    Pi.single_eq_same,smul_eq_mul,mul_one]

/-- Once a unit entry is fixed, all other entries vanish at zero. -/
private theorem factor_zero {k : J} (hk : P k ∣ 1) {j : J} (hj : j ≠ k) :
    (P j).eval 0 = 0 := by
  have h (y : I → ℤ[X]) (i : J) :
      -((d ⬝ᵥ y).eval 0 * (U d i).eval 0) = (P i).eval 0 * (V y i).eval 0 := by
    simpa using congrArg (eval 0) (hUV y i)
  obtain ⟨z,hz⟩ := V.surjective (Pi.single k 1)
  have hn : (d ⬝ᵥ z).eval 0 ≠ 0 := by
    intro h0
    have hh := h z k
    rw [h0,zero_mul,neg_zero,hz,Pi.single_eq_same,eval_one,mul_one] at hh
    exact ((isUnit_of_dvd_one hk).map (evalRingHom (0 : ℤ))).ne_zero hh.symm
  have hh := h z j
  rw [hz,Pi.single_eq_of_ne hj,eval_zero,mul_zero,neg_eq_zero,mul_eq_zero] at hh
  obtain ⟨y,hy⟩ := V.surjective (Pi.single j 1)
  have e := h y j
  rw [hh.resolve_left hn,mul_zero,neg_zero,hy,Pi.single_eq_same,eval_one,mul_one] at e
  exact e.symm

variable [Fintype J]

/-- At `r` every null vector is proportional over `ℚ` to `d(r)`, so just one entry vanishes. -/
private theorem factor_root (he : d ⬝ᵥ d = C r) (hr : r ≠ 0) :
    ∃! j, (P j).eval r = 0 := by
  obtain ⟨l,hl⟩ : ∃ l, (V d l).eval r ≠ 0 := by
    by_contra! hv
    have hz := eval_image_zero V.symm.toLinearMap hv
    change ∀ i, (V.symm (V d) i).eval r = 0 at hz
    rw [V.symm_apply_apply] at hz
    have h := congrArg (eval r) he
    simp [dotProduct,eval_finset_sum,hz,hr.symm] at h
  refine ⟨l,?_,?_⟩
  · have h := congrArg (eval r) (hUV d l)
    rw [he,← sub_smul,map_smul,Pi.smul_apply,smul_eq_mul,eval_mul,eval_sub,eval_X,
      eval_C,sub_self,zero_mul,eval_mul,eq_comm,mul_eq_zero] at h
    exact h.resolve_right hl
  intro j hj
  by_contra hjl
  obtain ⟨y,hy⟩ := V.surjective (Pi.single j 1)
  let z := (X : ℤ[X]) • y - (d ⬝ᵥ y) • d
  have hz (m : J) : (U z m).eval r = 0 := by
    unfold z
    rw [hUV,hy,eval_mul]
    by_cases hm : m = j
    · rw [hm,hj,zero_mul]
    rw [Pi.single_eq_of_ne hm,eval_zero,mul_zero]
  have hv (m : J) :
      r * (V y m).eval r - (d ⬝ᵥ y).eval r * (V d m).eval r = 0 := by
    have hh := eval_image_zero (U.symm.trans V).toLinearMap hz m
    change (V (U.symm (U z)) m).eval r = 0 at hh
    rw [U.symm_apply_apply] at hh
    unfold z at hh
    simpa using hh
  have h := hv l
  rw [hy,Pi.single_eq_of_ne (Ne.symm hjl),eval_zero,mul_zero,zero_sub,neg_eq_zero,
    mul_eq_zero] at h
  have h' := hv j
  rw [h.resolve_right hl,zero_mul,sub_zero,hy,Pi.single_eq_same,eval_one,mul_one] at h'
  exact hr h'

/-- For an integral diagonalization with a unit entry the remaining
factors are forced up to sign. The indices may be permuted. -/
theorem rankOne_integral_unique (he : d ⬝ᵥ d = C r) (hr : r ≠ 0)
    (hu : ∃ k, P k ∣ 1) :
    ∃ a b : J, a ≠ b ∧ ∀ j, P j = rankOneFactor a b X (C r) j ∨
      P j = -rankOneFactor a b X (C r) j := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb,hb'⟩ := factor_root U V hUV he hr
  have hab : a ≠ b := by
    intro e
    rw [← e] at hb
    exact ((isUnit_of_dvd_one ha).map (evalRingHom r)).ne_zero hb
  refine ⟨a,b,hab,fun j => ?_⟩
  by_cases hj : j = a
  · subst j
    rw [rankOneFactor,if_pos rfl]
    exact associated_sign (associated_of_dvd_dvd (one_dvd _) ha)
  have hx : X ∣ P j := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact factor_zero U V hUV ha hj
  obtain ⟨g,hg⟩ := hx
  have hd := factor_divides U V hUV he j
  rw [hg,mul_dvd_mul_iff_left X_ne_zero] at hd
  rw [rankOneFactor,if_neg hj,hg]
  rcases (irreducible_X_sub_C r).dvd_iff.mp hd with h|h
  · have hne : j ≠ b := by
      intro e
      rw [← e,hg,eval_mul,eval_X] at hb
      exact mul_ne_zero hr (h.map (evalRingHom r)).ne_zero hb
    rw [if_neg hne]
    exact associated_sign ⟨h.unit,rfl⟩
  have heq : j = b := hb' j (dvd_iff_isRoot.mp (by
    rw [hg]
    exact dvd_mul_of_dvd_right h.dvd _))
  rw [if_pos heq]
  exact associated_sign (h.mul_left X)

end Critical.Pencil
