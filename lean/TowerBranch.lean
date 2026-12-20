import TowerRing

/-! # Restriction, induction, and the coset permutation representation -/

noncomputable section
namespace Critical.Virtual
open Gaetz Characters
open scoped Classical Matrix
variable {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (i : G →* H)

theorem branching_integral (χ : IrreducibleCharacter G) (ψ : IrreducibleCharacter H) :
    ∃ m : ℕ, branching i χ ψ = (m : ℂ) := by
  obtain ⟨_,R,_,hr⟩ := unpackIrrep χ
  obtain ⟨_,S,_,hs⟩ := unpackIrrep ψ
  exact ⟨_,branching_finrank i χ ψ R S (congrFun hr) (congrFun hs)⟩

def multiplicity : Matrix (IrreducibleCharacter H) (IrreducibleCharacter G) ℤ :=
  Matrix.of fun ψ χ => (branching_integral i χ ψ).choose

theorem multiplicity_cast (χ : IrreducibleCharacter G) (ψ : IrreducibleCharacter H) :
    (multiplicity i ψ χ : ℂ) = branching i χ ψ := by
  rw [(branching_integral i χ ψ).choose_spec]
  simp [multiplicity]

def ind : Virtual G →ₗ[ℤ] Virtual H := (multiplicity i).mulVecLin

def res : Virtual H →ₗ[ℤ] Virtual G := (multiplicity i)ᵀ.mulVecLin

theorem ind_apply (x : Virtual G) (ψ : IrreducibleCharacter H) :
    ind i x ψ = ∑ χ, multiplicity i ψ χ * x χ := rfl

theorem res_apply (x : Virtual H) (χ : IrreducibleCharacter G) :
    res i x χ = ∑ ψ, multiplicity i ψ χ * x ψ := rfl

theorem ind_nonneg {x : Virtual G} (h : 0 ≤ x) : 0 ≤ ind i x := by
  intro ψ
  rw [ind_apply]
  exact Finset.sum_nonneg fun χ _ => mul_nonneg (Int.natCast_nonneg _) (h χ)

theorem res_nonneg {x : Virtual H} (h : 0 ≤ x) : 0 ≤ res i x := by
  intro χ
  rw [res_apply]
  exact Finset.sum_nonneg fun ψ _ => mul_nonneg (Int.natCast_nonneg _) (h ψ)

theorem induce_class (f : G → ℂ) : IsClassFunction (induce i f) := by
  intro t g
  unfold induce
  rw [← Equiv.sum_comp (Equiv.mulLeft t)
    (fun y => ∑ a : G, if y⁻¹ * g * y = i a then f a else 0)]
  simp only [Equiv.coe_mulLeft,mul_inv_rev,mul_assoc]

omit [Fintype G] [Fintype H] in
theorem restrict_class {f : H → ℂ} (hf : IsClassFunction f) : IsClassFunction (f ∘ i) := by
  intro t g
  simp only [Function.comp_apply,map_mul,map_inv]
  exact hf _ _

theorem branching_pair (χ : IrreducibleCharacter G) (ψ : IrreducibleCharacter H) :
    characterPair (ψ.val ∘ i) χ.val = branching i χ ψ := by
  simp only [characterPair,branching,Function.comp_apply,char_inverse,mul_comm]

theorem induce_pair (f : G → ℂ) (ψ : IrreducibleCharacter H) :
    characterPair (induce i f) ψ.val = characterPair f (ψ.val ∘ i) := by
  simpa only [characterPair,Function.comp_apply,map_inv] using
    induction_reciprocity i f ψ.val (class_of_irred ψ)

theorem character_res (x : Virtual H) :
    character (res i x) = character x ∘ i := by
  apply class_ext (character_class _) (restrict_class _ (character_class _))
  intro χ
  rw [character_pair,res_apply,Int.cast_sum]
  simp only [characterPair,Function.comp_apply,character_apply,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [Int.cast_mul,multiplicity_cast,← branching_pair,characterPair,mul_comm]
  simp only [Function.comp_apply,← Finset.mul_sum,mul_div_assoc]

theorem character_ind (x : Virtual G) :
    character (ind i x) = induce i (character x) := by
  apply class_ext (character_class _) (induce_class _ _)
  intro ψ
  rw [character_pair,ind_apply,Int.cast_sum,induce_pair]
  simp only [characterPair,Function.comp_apply,character_apply,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Int.cast_mul,multiplicity_cast,← branching_pair,characterPair_comm,characterPair,mul_comm]
  simp only [Function.comp_apply,← Finset.mul_sum,mul_div_assoc]

theorem projection_formula {f : H → ℂ} (hf : IsClassFunction f) (g : G → ℂ) (y : H) :
    induce i (fun a => g a * f (i a)) y = induce i g y * f y := by
  unfold induce
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split
  · rename_i he
    change g x * f (i x) = _
    rw [← he,hf]
  · exact (zero_mul _).symm

theorem coset_character (hi : Function.Injective i) (x : Virtual H) (y : H) :
    character (ind i (res i x)) y = (fixed i y : ℂ) * character x y := by
  rw [character_ind,character_res,← induce_one i hi]
  simpa only [Function.comp_def,one_mul] using
    projection_formula i (character_class x) (fun _ => 1) y

theorem coset_tensor (x : Virtual H) :
    ind i (res i x) = mulBy (ind i (unit G)) x := by
  apply character_injective
  funext y
  rw [character_mulBy,character_ind,character_ind,character_res,character_unit,Pi.mul_apply]
  simpa only [Function.comp_def,one_mul] using
    projection_formula i (character_class x) (fun _ => 1) y

end Critical.Virtual
