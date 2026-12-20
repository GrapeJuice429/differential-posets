import CritReduction
import CritCritical
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.Content

/-!
# Polynomial blocks over the prime fields

The reduction of a two-relation integer block is the quotient by the monic
gcd over the prime field. Its dimension can be counted root by root, with
the zero polynomial in the second slot handled explicitly.
-/

noncomputable section
namespace Critical
open Module Polynomial Submodule

variable {p : ℕ}

/-- Coefficient reduction of an integer polynomial. -/
def reducePoly (p : ℕ) : ℤ[X] →+* (ZMod p)[X] := Polynomial.mapRingHom (Int.castRingHom _)

theorem reducePoly_apply (p : ℕ) (f : ℤ[X]) :
    reducePoly p f = f.map (Int.castRingHom _) := rfl

@[simp] theorem reducePoly_X (p : ℕ) : reducePoly p X = X := Polynomial.map_X _
@[simp] theorem reducePoly_C (p : ℕ) (z : ℤ) :
    reducePoly p (C z) = C (z : ZMod p) := Polynomial.map_C _

theorem reducePoly_surjective (p : ℕ) : Function.Surjective (reducePoly p) :=
  Polynomial.map_surjective _ ZMod.intCast_surjective

theorem reducePoly_zero (p : ℕ) (f : ℤ[X]) :
    reducePoly p f = 0 ↔ C (p : ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp only [reducePoly_apply, coeff_map, coeff_zero, Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem reducePoly_eval (p : ℕ) (f : ℤ[X]) (a : ℤ) :
    (reducePoly p f).eval (a : ZMod p) = (↑(f.eval a) : ZMod p) := by
  rw [reducePoly_apply,eval_map]
  exact Polynomial.eval₂_at_apply (p := f) (Int.castRingHom (ZMod p)) a

section Reduction

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem reduced_presentation (q : A →ₗ[ℤ] B) (g : A →ₗ[ℤ] C)
    (hq : Function.Surjective q) (hg : Function.Surjective g)
    (h : ∀ x, g x = 0 ↔ ∃ y, q x = (p : ℤ) • y) :
    Nonempty (ModN B p ≃ₗ[ℤ] C) := by
  let f := (reduction B p).comp q
  have hf : Function.Surjective f := (reduction_surjective B p).comp hq
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,h]
    change reduction B p (q x) = 0 ↔ _
    rw [reduction_eq_zero]
    exact exists_congr fun _ => eq_comm
  exact ⟨(f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (g.quotKerEquivOfSurjective hg))⟩

theorem zmod_equiv_rank [Module (ZMod p) B] [Module (ZMod p) C] (e : B ≃ₗ[ℤ] C) :
    finrank (ZMod p) B = finrank (ZMod p) C :=
  (LinearEquiv.ofBijective (e.toLinearMap.toAddMonoidHom.toZModLinearMap p) e.bijective).finrank_eq

end Reduction

section Prime

variable [Fact p.Prime]

theorem block_mod_zero (P Q f : ℤ[X]) :
    gcd (reducePoly p P) (reducePoly p Q) ∣ reducePoly p f ↔
    ∃ y, cls P Q f = (p : ℤ) • y := by
  rw [gcd_dvd_iff_exists]
  constructor
  · rintro ⟨a,b,he⟩
    obtain ⟨u,rfl⟩ := reducePoly_surjective p a
    obtain ⟨v,rfl⟩ := reducePoly_surjective p b
    have hz : reducePoly p (f - (P * u + Q * v)) = 0 := by
      rw [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_mul,he,sub_self]
    obtain ⟨t,ht⟩ := (reducePoly_zero p _).mp hz
    refine ⟨cls P Q t, ?_⟩
    rw [← map_smul, Polynomial.smul_eq_C_mul]
    apply cls_eq.mpr
    exact ⟨u,v,by rw [← ht, sub_sub_cancel]⟩
  · rintro ⟨y,he⟩
    obtain ⟨t,rfl⟩ := cls_surjective P Q y
    rw [← map_smul,Polynomial.smul_eq_C_mul] at he
    obtain ⟨u,v,huv⟩ := cls_eq.mp he
    have hz := (reducePoly_zero p _).mpr (dvd_mul_right (C (p : ℤ)) t)
    have hh := congrArg (reducePoly p) huv
    rw [_root_.map_sub,hz,sub_zero,_root_.map_add,_root_.map_mul,_root_.map_mul] at hh
    exact ⟨_,_,hh⟩

theorem reduce_block (P Q : ℤ[X]) :
    Nonempty (ModN (Block P Q) p ≃ₗ[ℤ]
      AdjoinRoot (gcd (reducePoly p P) (reducePoly p Q))) := by
  let G := gcd (reducePoly p P) (reducePoly p Q)
  let g := ((AdjoinRoot.mk G).comp (reducePoly p)).toAddMonoidHom.toIntLinearMap
  apply reduced_presentation (cls P Q) g (cls_surjective _ _)
    (AdjoinRoot.mk_surjective.comp (reducePoly_surjective p))
  intro f
  change AdjoinRoot.mk G (reducePoly p f) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero]
  exact block_mod_zero P Q f

theorem gcd_nonzero {K : Type} [Field K] [DecidableEq K] {P : K[X]} (hP : P ≠ 0)
    (Q : K[X]) : gcd P Q ≠ 0 := by
  intro he
  exact hP (zero_dvd_iff.mp (he ▸ gcd_dvd_left P Q))

theorem gcd_monic {K : Type} [Field K] [DecidableEq K] {P : K[X]} (hP : P ≠ 0)
    (Q : K[X]) : (gcd P Q).Monic :=
  (normalize_eq_self_iff_monic (gcd_nonzero hP Q)).mp (normalize_gcd _ _)

theorem block_modDim {P : ℤ[X]} (hP : P.Monic) (Q : ℤ[X]) :
    modDim (Block P Q) p = (gcd (reducePoly p P) (reducePoly p Q)).natDegree := by
  have h := gcd_monic (show reducePoly p P ≠ 0 from (hP.map (Int.castRingHom (ZMod p))).ne_zero)
    (reducePoly p Q)
  unfold modDim
  rw [zmod_equiv_rank (p := p) (reduce_block (p := p) P Q).some,
    finrank_eq_card_basis (AdjoinRoot.powerBasisAux' h),Fintype.card_fin]

end Prime

section Roots

variable {K ι : Type} [Field K] [DecidableEq K]

theorem root_gcd {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) (u : K) :
    rootMultiplicity u (gcd P Q) = min (rootMultiplicity u P) (rootMultiplicity u Q) := by
  apply Nat.le_antisymm
  · rw [le_min_iff, le_rootMultiplicity_iff hP, le_rootMultiplicity_iff hQ,
      ← dvd_gcd_iff]
    exact pow_rootMultiplicity_dvd _ _
  · rw [le_rootMultiplicity_iff (gcd_nonzero hP Q), dvd_gcd_iff,
      ← le_rootMultiplicity_iff hP, ← le_rootMultiplicity_iff hQ]
    exact ⟨min_le_left _ _,min_le_right _ _⟩

theorem root_prod (s : Finset ι) (v : ι → K) (u : K) :
    rootMultiplicity u (∏ i ∈ s, (X - C (v i))) = (s.filter fun i => u = v i).card := by
  classical
  have he : (∏ i ∈ s, (X - C (v i))) = ((s.val.map v).map fun a => X - C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [he, ← count_roots,roots_multiset_prod_X_sub_C,Multiset.count_map]
  rfl

theorem gcd_sum_roots [Fintype K] (s : Finset ι) (v : ι → K) (Q : K[X])
    (bound : ℕ) (hb : s.card ≤ bound) :
    (gcd (∏ i ∈ s, (X - C (v i))) Q).natDegree =
      ∑ u : K, min (if Q = 0 then bound else rootMultiplicity u Q)
        (s.filter fun i => u = v i).card := by
  let P := ∏ i ∈ s, (X - C (v i))
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hs : Splits (RingHom.id K) P := splits_prod _ fun _ _ => splits_X_sub_C _
  have hg := splits_of_splits_of_dvd _ hp hs (gcd_dvd_left P Q)
  rw [← splits_iff_card_roots.mp hg,
    ← Multiset.sum_count_eq_card (s := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro u _
  rw [count_roots]
  by_cases hq : Q = 0
  · subst Q
    have hm : P.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    rw [if_pos rfl, gcd_zero_right,hm.normalize_eq_self,root_prod,
      min_eq_right ((Finset.card_filter_le _ _).trans hb)]
  · rw [if_neg hq,root_gcd hp hq,min_comm,root_prod]

end Roots
end Critical
