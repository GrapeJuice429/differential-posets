import TowerFixedFusion
import Mathlib.Algebra.BigOperators.Field

/-!
# The class-function norm identity in a dual tower

The adjunction and norm computation in Section 9 work for arbitrary complex
class functions. No character expansion is needed.
-/
namespace Critical.Gaetz
open scoped Classical ComplexConjugate

section
variable {A B : Type} [Fintype A] [Fintype B]

noncomputable def classInner (χ ψ : A → ℂ) : ℂ :=
  (∑ x, χ x * conj (ψ x)) / Fintype.card A

noncomputable def classNormSq (χ : A → ℂ) : ℝ :=
  (∑ x, Complex.normSq (χ x)) / Fintype.card A

theorem classInner_self (χ : A → ℂ) : classInner χ χ = (classNormSq χ : ℂ) := by
  simp only [classInner,classNormSq,Complex.mul_conj,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_natCast]

theorem classInner_symm (χ ψ : A → ℂ) : classInner χ ψ = conj (classInner ψ χ) := by
  simp only [classInner,map_div₀,map_sum,map_natCast,map_mul,Complex.conj_conj,mul_comm]

theorem classInner_add (χ ψ ω : A → ℂ) :
    classInner (fun x => χ x + ψ x) ω = classInner χ ω + classInner ψ ω := by
  simp only [classInner,add_mul,Finset.sum_add_distrib,add_div]

theorem classInner_scale (χ ψ : A → ℂ) (z : ℂ) :
    classInner (fun x => z * χ x) ψ = z * classInner χ ψ := by
  simp only [classInner,mul_assoc,← Finset.mul_sum,mul_div_assoc]

variable [Group A] [Group B]

/-- Adjointness on complex class functions for the exact induction used in
the definition of duality. -/
theorem classInner_induce (j : A →* B) (χ : A → ℂ) {ψ : B → ℂ} (hψ : IsClassFunction ψ) :
    classInner (induce j χ) ψ = classInner χ (ψ ∘ j) := by
  have hs (t : B) :
      ∑ x : B, ∑ a : A, (if t⁻¹*x*t = j a then χ a else 0) * conj (ψ x) =
        ∑ a : A, χ a * conj (ψ (j a)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have iff (x : B) : t⁻¹*x*t = j a ↔ x = t*j a*t⁻¹ := by
      rw [mul_assoc,inv_mul_eq_iff_eq_mul,eq_mul_inv_iff_mul_eq]
    have eq : ψ (t*j a*t⁻¹) = ψ (j a) := by simpa only [inv_inv] using hψ t⁻¹ (j a)
    simp only [iff,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,eq]
  simp only [classInner,induce,div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div,
    Function.comp_apply]
  rw [Finset.sum_comm]
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_div_assoc,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem normSq_induce (j : A →* B) (χ : A → ℂ) :
    (classNormSq (induce j χ) : ℂ) = classInner (induce j χ ∘ j) χ := by
  rw [← classInner_self, classInner_symm, classInner_induce _ _ (class_induced _ _),
    ← classInner_symm]

end

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem dual_normSq_zero (ht : IsDualTower i r) {χ : G 0 → ℂ} (hχ : IsClassFunction χ) :
    classNormSq (induce (i 0) χ) = (r : ℝ) * classNormSq χ := by
  apply Complex.ofReal_injective
  rw [normSq_induce,show induce (i 0) χ ∘ i 0 = fun x => (r : ℂ) * χ x from
    funext (ht.1 χ hχ),classInner_scale,classInner_self,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem dual_normSq (ht : IsDualTower i r) (n : ℕ)
    {χ : G (n+1) → ℂ} (hχ : IsClassFunction χ) :
    classNormSq (induce (i (n+1)) χ) =
      classNormSq (χ ∘ i n) + (r : ℝ) * classNormSq χ := by
  have e : induce (i (n+1)) χ ∘ i (n+1) =
      fun x => (r : ℂ)*χ x + induce (i n) (χ ∘ i n) x :=
    funext fun x => sub_eq_iff_eq_add.mp (ht.2 n χ hχ x)
  apply Complex.ofReal_injective
  rw [normSq_induce,e,classInner_add,classInner_scale,classInner_induce _ _ hχ,
    classInner_self,classInner_self,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,
    add_comm]

end Critical.Gaetz
