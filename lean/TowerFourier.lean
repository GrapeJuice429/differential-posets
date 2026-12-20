import TowerUyarWreath

/-!
# Irreducible characters form a basis of the complex class functions

For the spanning assertion we convolve against every irreducible. Centrality
makes each resulting endomorphism scalar. Its trace determines this scalar,
and the decomposition of the regular character detects the original function.
-/

noncomputable section
namespace Critical
open Gaetz
open scoped Classical

instance irrFintype (G : Type) [Group G] [Fintype G] : Fintype (IrreducibleCharacter G) :=
  @Fintype.ofFinite _ (finite_characters G)

instance irrNonempty (G : Type) [Group G] [Fintype G] : Nonempty (IrreducibleCharacter G) :=
  ⟨trivialChar G⟩

namespace Characters
variable {G : Type} [Group G] [Fintype G]

theorem class_of_irred (χ : IrreducibleCharacter G) : IsClassFunction χ.val := by
  obtain ⟨d,ρ,_,he⟩ := unpackIrrep χ
  intro g x
  rw [he]
  simpa only [inv_inv] using ComplexRep.char_conj (matrixRep ρ) x g⁻¹

theorem zero_convolution {f : G → ℂ} (hf : IsClassFunction f)
    (χ : IrreducibleCharacter G) (h : characterPair f χ.val = 0) (g : G) :
    ∑ x, f x * χ.val (g*x⁻¹) = 0 := by
  obtain ⟨d,R,hr,he⟩ := unpackIrrep χ
  let ρ := matrixRep R
  let T := ∑ x : G, f x • ρ x⁻¹
  have comm (t : G) : T * ρ t = ρ t * T := by
    let e := (Equiv.mulLeft t⁻¹).trans (Equiv.mulRight t)
    unfold T
    rw [Finset.sum_mul, Finset.mul_sum,
      ← e.sum_comp (fun y : G => ρ t * (f y • ρ y⁻¹))]
    apply Finset.sum_congr rfl
    intro x _
    change _ = ρ t * (f (t⁻¹*x*t) • ρ (t⁻¹*x*t)⁻¹)
    rw [hf, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul,
      show t*(t⁻¹*x*t)⁻¹ = x⁻¹*t by group]
  let L : ρ.IntertwiningMap ρ :=
    ComplexRep.IntertwiningMap.ofLinearMap T fun t v => LinearMap.congr_fun (comm t) v
  obtain ⟨a,ha⟩ := ComplexRep.IsIrreducible.scalar L
  have ht : T = a • (1 : Module.End ℂ (Fin d → ℂ)) :=
    congrArg ComplexRep.IntertwiningMap.toLinearMap ha.symm
  have eval (y : G) : ∑ x, f x * χ.val (y*x⁻¹) = a * χ.val y := by
    calc
      _ = LinearMap.trace ℂ _ (ρ y * T) := by
        unfold T
        rw [Finset.mul_sum,map_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_smul_comm, ← map_mul, map_smul, he]
        rfl
      _ = _ := by rw [ht,mul_smul_comm,mul_one,map_smul,he]; rfl
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : ∑ x, f x * χ.val x⁻¹ = 0 := (div_eq_zero_iff.mp h).resolve_right hc
  have ha' := eval 1
  simp only [one_mul, hh, charDegree_one] at ha'
  have hz := (mul_eq_zero.mp ha'.symm).resolve_right
    (Nat.cast_ne_zero.mpr (charDegree_pos χ).ne')
  rw [eval, hz, zero_mul]

theorem class_ext_zero {f : G → ℂ} (hf : IsClassFunction f)
    (h : ∀ χ : IrreducibleCharacter G, characterPair f χ.val = 0) : f = 0 := by
  obtain ⟨m,L,hL⟩ := regular_character_decomposition G
  funext g
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  calc
    _ = ∑ x, f x * (if g*x⁻¹ = 1 then (Fintype.card G : ℂ) else 0) := by
      simp [mul_inv_eq_one, mul_ite]
    _ = ∑ i, ∑ x, f x * (L i).val (g*x⁻¹) := by
      simp_rw [hL,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by simp [fun i => zero_convolution hf (L i) (h (L i)) g]

theorem class_ext {f g : G → ℂ} (hf : IsClassFunction f) (hg : IsClassFunction g)
    (h : ∀ χ : IrreducibleCharacter G, characterPair f χ.val = characterPair g χ.val) :
    f = g := by
  apply sub_eq_zero.mp
  apply class_ext_zero
  · intro t y
    rw [Pi.sub_apply, Pi.sub_apply, hf, hg]
  · intro χ
    simp only [characterPair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_div]
    exact sub_eq_zero.mpr (h χ)

def synth (a : IrreducibleCharacter G → ℂ) (g : G) : ℂ :=
  ∑ χ, a χ * χ.val g

theorem synth_class (a : IrreducibleCharacter G → ℂ) : IsClassFunction (synth a) := by
  intro t g
  unfold synth
  exact Finset.sum_congr rfl fun χ _ => by rw [class_of_irred χ]

theorem synth_pair (a : IrreducibleCharacter G → ℂ) (χ : IrreducibleCharacter G) :
    characterPair (synth a) χ.val = a χ := by
  unfold characterPair synth
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, character_orthogonal_sum]
  simp [mul_ite]

theorem reconstruct {f : G → ℂ} (hf : IsClassFunction f) :
    synth (fun χ : IrreducibleCharacter G => characterPair f χ.val) = f :=
  class_ext (synth_class _) hf fun χ => synth_pair _ χ

theorem synth_injective : Function.Injective (synth (G := G)) := by
  intro a b he
  funext χ
  rw [← synth_pair a χ, ← synth_pair b χ, he]

/-- The number of colors is the number of conjugacy classes. -/
theorem card_irreducibles (G : Type) [Group G] [Fintype G] :
    Nat.card (IrreducibleCharacter G) = Nat.card (ConjClasses G) := by
  let _ : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  let _ := Fintype.ofFinite (ConjClasses G)
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card (α := ConjClasses G)]
    exact irreducible_card_le_classes ConjClasses.mk
      (fun _ _ h => ConjClasses.mk_eq_mk_iff_isConj.mp h)
  let f : (ConjClasses G → ℂ) →ₗ[ℂ] (IrreducibleCharacter G → ℂ) :=
    { toFun := fun u χ => characterPair (u ∘ ConjClasses.mk) χ.val
      map_add' := by
        intro u v
        funext χ
        simp [characterPair,add_mul,Finset.sum_add_distrib,add_div]
      map_smul' := by
        intro z u
        funext χ
        simp [characterPair,mul_assoc,← Finset.mul_sum,mul_div_assoc] }
  have cls (u : ConjClasses G → ℂ) : IsClassFunction (u ∘ ConjClasses.mk) := by
    intro t g
    apply congrArg u
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t,by group⟩)
  have hinj : Function.Injective f := by
    intro u v h
    have h' := class_ext (cls u) (cls v) fun χ => congrFun h χ
    funext C
    obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective C
    exact congrFun h' g
  simpa only [Nat.card_eq_fintype_card,Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective hinj

end Characters
end Critical
