import TowerUyarDefs
import Mathlib.Data.Complex.BigOperators

/-!
# Class functions and fusion in a dual tower

Section 9 uses the adjunction of induction and restriction. There is also
a direct right inverse to restriction. The composite Res Ind is pointwise
multiplication by Res Ind 1, whose real part is at least r. This uses only
the class-function relation, even before injectivity of the group maps or
a condition on the bottom group.
-/

namespace Critical.Gaetz
open scoped Classical

section
variable {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]

theorem class_induced (j : A →* B) (χ : A → ℂ) : IsClassFunction (induce j χ) := by
  intro t x
  unfold induce
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft t)
    (fun g => ∑ a : A, if g⁻¹ * x * g = j a then χ a else 0))
  simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_assoc]

theorem induce_restricted (j : A →* B) {χ : B → ℂ} (hχ : IsClassFunction χ) (x : B) :
    induce j (χ ∘ j) x = induce j (fun _ => 1) x * χ x := by
  unfold induce
  rw [div_mul_eq_mul_div]
  congr 1
  simp only [Finset.sum_mul, Function.comp_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
  split
  · next h => rw [← h, hχ]
  · rfl

theorem induced_one_nonneg (j : A →* B) (x : B) : 0 ≤ (induce j (fun _ => 1) x).re := by
  simp only [induce, Complex.div_natCast_re, Complex.re_sum]
  refine div_nonneg (Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun a _ => ?_)
    (Nat.cast_nonneg _)
  split <;> simp

omit [Fintype A] [Fintype B] in
theorem conj_class_stable (x t y : A) : IsConj x (t⁻¹*y*t) ↔ IsConj x y := by
  have e : IsConj y (t⁻¹*y*t) := isConj_iff.mpr ⟨t⁻¹, by rw [inv_inv]⟩
  exact ⟨fun h => h.trans e.symm, fun h => h.trans e⟩

omit [Fintype A] [Fintype B] in
theorem no_fusion_of_class_extension (j : A →* B)
    (ext : ∀ χ : A → ℂ, IsClassFunction χ → ∃ ψ : B → ℂ, IsClassFunction ψ ∧ ψ ∘ j = χ)
    (x y : A) : IsConj (j x) (j y) ↔ IsConj x y := by
  constructor
  · intro h
    let χ (u : A) : ℂ := if IsConj x u then 1 else 0
    obtain ⟨ψ,hψ,hres⟩ := ext χ (fun t u => by simp only [χ,conj_class_stable])
    obtain ⟨g,hg⟩ := isConj_iff.mp h
    have he : χ y = χ x := by
      rw [← hres,Function.comp_apply,Function.comp_apply,← hg]
      simpa only [inv_inv] using hψ g⁻¹ (j x)
    by_contra hn
    rw [show χ y = 0 from if_neg hn,show χ x = 1 from if_pos (IsConj.refl _)] at he
    exact zero_ne_one he
  · intro h
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨j g, by rw [map_mul, map_mul, map_inv]⟩

end

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem dual_res_ind (ht : IsDualTower i r) (n : ℕ)
    {χ : G n → ℂ} (hχ : IsClassFunction χ) (x : G n) :
    induce (i n) χ (i n x) = induce (i n) (fun _ => 1) (i n x) * χ x := by
  cases n with
  | zero => rw [ht.1 χ hχ, ht.1 _ (fun _ _ => rfl), mul_one]
  | succ n =>
    have e := ht.2 n (fun _ => 1) (fun _ _ => rfl) x
    change _ - induce (i n) (fun _ => 1) x = _ * 1 at e
    rw [sub_eq_iff_eq_add, mul_one] at e
    rw [sub_eq_iff_eq_add.mp (ht.2 n χ hχ x), induce_restricted _ hχ, e, add_mul]

theorem dual_multiplier_lower (ht : IsDualTower i r) (n : ℕ) (x : G n) :
    (r : ℝ) ≤ (induce (i n) (fun _ => 1) (i n x)).re := by
  cases n with
  | zero => rw [ht.1 _ (fun _ _ => rfl),mul_one,Complex.natCast_re]
  | succ n =>
    have e := ht.2 n (fun _ => 1) (fun _ _ => rfl) x
    change _ - induce (i n) (fun _ => 1) x = _ * 1 at e
    rw [sub_eq_iff_eq_add.mp e, mul_one, Complex.add_re, Complex.natCast_re]
    exact le_add_of_nonneg_right (induced_one_nonneg _ _)

theorem dual_multiplier_ne (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) (x : G n) :
    induce (i n) (fun _ => 1) (i n x) ≠ 0 := by
  intro h
  have hpos : (0 : ℝ) < r := by exact_mod_cast hr
  have e := dual_multiplier_lower ht n x
  rw [h, Complex.zero_re] at e
  exact hpos.not_ge e

theorem dual_induction_injective (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ)
    {χ ψ : G n → ℂ} (hχ : IsClassFunction χ) (hψ : IsClassFunction ψ)
    (he : induce (i n) χ = induce (i n) ψ) : χ = ψ := by
  funext x
  apply mul_left_cancel₀ (dual_multiplier_ne ht hr n x)
  rw [← dual_res_ind ht n hχ, ← dual_res_ind ht n hψ, he]

/-- Every complex class function extends one step up the tower. -/
theorem dual_restriction_onto (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ)
    (χ : G n → ℂ) (hχ : IsClassFunction χ) :
    ∃ ψ : G (n+1) → ℂ, IsClassFunction ψ ∧ ψ ∘ i n = χ := by
  let θ (x : G n) := χ x / induce (i n) (fun _ => 1) (i n x)
  have hθ : IsClassFunction θ := by
    intro g x
    simp only [θ,hχ g x,map_mul,map_inv,class_induced (i n) (fun _ => 1) (i n g) (i n x)]
  refine ⟨induce (i n) θ,class_induced _ _,funext fun x => ?_⟩
  rw [Function.comp_apply, dual_res_ind ht n hθ]
  exact mul_div_cancel₀ _ (dual_multiplier_ne ht hr n x)

theorem dual_no_fusion_step (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) (x y : G n) :
    IsConj (i n x) (i n y) ↔ IsConj x y :=
  no_fusion_of_class_extension _ (dual_restriction_onto ht hr n) x y

/-- The positive duality relation already forces injectivity of each group map. -/
theorem dual_map_injective (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) :
    Function.Injective (i n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  apply isConj_one_left.mp
  exact (dual_no_fusion_step ht hr n x 1).mp (by rw [map_one, hx])

end Critical.Gaetz
