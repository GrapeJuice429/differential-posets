import TowerBranch
import CritSystem

/-!
# Duality on representation rings and on class functions

The relation on the integral lattice is equivalent to the class-function
hypothesis in the tower classification.
-/

noncomputable section
namespace Critical
open Gaetz Virtual Characters
open scoped Classical

section
variable {A B : Type} [Group A] [Fintype A] [Group B] [Fintype B]

def induceLin (i : A →* B) (x : B) : (A → ℂ) →ₗ[ℂ] ℂ where
  toFun f := induce i f x
  map_add' := by
    intro f g
    simp only [induce,Pi.add_apply,← add_div,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  map_smul' := by
    intro a f
    simp only [induce,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc,
      Finset.mul_sum,mul_ite,mul_zero]

theorem class_lin_ext (f g : (A → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ χ : IrreducibleCharacter A, f χ.val = g χ.val) {u : A → ℂ}
    (hu : IsClassFunction u) : f u = g u := by
  have he : (∑ χ : IrreducibleCharacter A, characterPair u χ.val • χ.val) = u := by
    ext x
    rw [Finset.sum_apply]
    exact congrFun (reconstruct hu) x
  rw [← he,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [map_smul,map_smul,h χ]

end

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

/-- The representation ring identity, including the bottom rank. -/
def RingDual (i : ∀ n, G n →* G (n+1)) (r : ℕ) : Prop :=
  (res (i 0)).comp (ind (i 0)) = (r : ℤ) • LinearMap.id ∧
    ∀ n, (res (i (n+1))).comp (ind (i (n+1))) =
      (ind (i n)).comp (res (i n)) + (r : ℤ) • LinearMap.id

theorem ringDual_iff : RingDual i r ↔ IsDualTower i r := by
  constructor
  · rintro ⟨h₀,h⟩
    constructor
    · intro f hf x
      refine class_lin_ext (induceLin (i 0) (i 0 x))
        ((r : ℂ) • LinearMap.proj x) (fun χ => ?_) hf
      have he := congrArg (fun u => character u x) (LinearMap.congr_fun h₀ (basis χ))
      simpa only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,
        character_res,character_ind,character_basis,Function.comp_apply,map_smul,
        Pi.smul_apply,@zsmul_eq_mul ℂ _,Int.cast_natCast] using he
    intro n f hf x
    let P : (G (n+1) → ℂ) →ₗ[ℂ] (G n → ℂ) :=
      { toFun := fun u => u ∘ i n
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine class_lin_ext (induceLin (i (n+1)) (i (n+1) x) -
      (induceLin (i n) x).comp P) ((r : ℂ) • LinearMap.proj x) (fun χ => ?_) hf
    have he := congrArg (fun u => character u x) (LinearMap.congr_fun (h n) (basis χ))
    apply sub_eq_iff_eq_add'.mpr
    simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,character_res,character_ind,character_basis,Function.comp_apply,
      map_smul,map_add,Pi.add_apply,Pi.smul_apply,@zsmul_eq_mul ℂ _,Int.cast_natCast] using he
  rintro ⟨h₀,h⟩
  constructor
  · apply LinearMap.ext
    intro x
    apply character_injective
    funext g
    simpa only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,
      character_res,character_ind,Function.comp_apply,map_smul,
      Pi.smul_apply,@zsmul_eq_mul ℂ _,Int.cast_natCast] using h₀ _ (character_class x) g
  intro n
  apply LinearMap.ext
  intro x
  apply character_injective
  funext g
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply,character_res,character_ind,Function.comp_apply,
    map_smul,map_add,Pi.add_apply,Pi.smul_apply,@zsmul_eq_mul ℂ _,Int.cast_natCast] using
      (sub_eq_iff_eq_add'.mp (h n _ (character_class x) g))

/-- Classification from the integral induction and restriction identity. -/
theorem RingDual.classification (h : RingDual i r) (h₀ : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (hr : 0 < r) :
    Fintype.card (G 1) = r ∧ ∃ e : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, e (n+1) (i n x) = stdIncl (G 1) n (e n x) :=
  tower_classification h₀ hi hr (ringDual_iff.mp h)

theorem RingDual.branching (h : RingDual i r) (h₀ : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (hr : 0 < r) : HasYoungBranching i :=
  (of_standard_branching h₀ hi hr (ringDual_iff.mp h) (standard_wreath_branching (G 1))).1

end Critical
