import TowerRegular
import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Why the critical quotient uses the full domain

For the stated word sums the quotient obtained by restricting the domain
maps onto K. Its kernel is cyclic of order |G|, so the two groups differ
whenever the group at the chosen rank is nontrivial.
-/
noncomputable section
namespace Critical.Virtual
open Gaetz
open scoped Classical

variable {G : Type} [Group G] [Fintype G] (x : Virtual G)

abbrev Aug (G : Type) [Group G] [Fintype G] := LinearMap.ker (dimension (G := G))

abbrev smallImage :=
  (LinearMap.range ((laplacian x).comp (Aug G).subtype)).comap (Aug G).subtype

abbrev bigImage := (LinearMap.range (laplacian x)).comap (Aug G).subtype

abbrev restrictedK := (Aug G) ⧸ smallImage x

lemma image_le : smallImage x ≤ bigImage x := by
  rintro z ⟨y,h⟩
  exact ⟨y.val,h⟩

def project : restrictedK x →ₗ[ℤ] K x := Submodule.factor (image_le x)
lemma onto : Function.Surjective (project x) := Submodule.factor_surjective (image_le x)

def relation : Virtual G →ₗ[ℤ] ↥(Aug G) :=
  (laplacian x).codRestrict (Aug G) fun y => range_laplacian x ⟨y,rfl⟩

lemma rel_mem (z : Virtual G) (hz : dimension z = 0) : relation x z ∈ smallImage x :=
  ⟨⟨z,hz⟩,rfl⟩

def record : ℤ →ₗ[ℤ] restrictedK x :=
  (smallImage x).mkQ.comp ((relation x).comp (LinearMap.toSpanSingleton ℤ _ (unit G)))

lemma record_apply (a : ℤ) :
    record x a = (smallImage x).mkQ (relation x (a • unit G)) := rfl

lemma record_range : LinearMap.range (record x) = LinearMap.ker (project x) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    rw [LinearMap.mem_ker,record_apply,project,Submodule.factor_mk,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨a • unit G,rfl⟩
  intro z hz
  obtain ⟨y,rfl⟩ := (smallImage x).mkQ_surjective z
  rw [LinearMap.mem_ker,project,Submodule.factor_mk,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨w,hw⟩ := hz
  have e : relation x w = y := Subtype.ext hw
  refine ⟨dimension w,?_⟩
  rw [record_apply,← e,← sub_eq_zero,← map_sub,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  apply rel_mem
  rw [map_sub,map_smul,dimension_unit,smul_eq_mul,mul_one,sub_self]

lemma record_zero (top : ∀ g : G, character x g = character x 1 → g = 1)
    (a : ℤ) : record x a = 0 ↔ (Fintype.card G : ℤ) ∣ a := by
  rw [record_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨z,hz⟩
    change laplacian x z.val = laplacian x (a • unit G) at hz
    have hz' : dimension z.val = 0 := z.property
    have h := dimension_ker x top (a • unit G - z.val) (by rw [map_sub,hz,sub_self])
    rw [map_sub,hz',map_smul,dimension_unit,smul_eq_mul,mul_one,sub_zero] at h
    exact ⟨_,h⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨w,hw,hd⟩ := regular_direction x
    let z := ((Fintype.card G : ℤ) * c) • unit G - c • w
    have hz : dimension z = 0 := by
      unfold z
      rw [map_sub,map_smul,map_smul,dimension_unit,hd,smul_eq_mul,
        smul_eq_mul,mul_one,mul_comm,sub_self]
    refine ⟨⟨z,hz⟩,?_⟩
    change laplacian x z = laplacian x _
    dsimp [z]
    rw [map_sub,map_smul (laplacian x) c,hw,smul_zero,sub_zero]

theorem restricted_kernel (top : ∀ g : G, character x g = character x 1 → g = 1) :
    Nonempty (LinearMap.ker (project x) ≃ₗ[ℤ] ZMod (Fintype.card G)) := by
  let q := (Int.castAddHom (ZMod (Fintype.card G))).toIntLinearMap
  have h : LinearMap.ker (record x) = LinearMap.ker q := by
    ext a
    rw [LinearMap.mem_ker,LinearMap.mem_ker,record_zero x top]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
  exact ⟨(LinearEquiv.ofEq _ _ (record_range x).symm).trans
    ((record x).quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ h).trans
      (q.quotKerEquivOfSurjective ZMod.intCast_surjective)))⟩

theorem restricted_card (top : ∀ g : G, character x g = character x 1 → g = 1) :
    Nat.card (restrictedK x) = Fintype.card G * Nat.card (K x) := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (project x)),
    Nat.card_congr (restricted_kernel x top).some.toEquiv, Nat.card_zmod,
    Nat.card_congr ((project x).quotKerEquivOfSurjective (onto x)).toEquiv]

end Critical.Virtual

namespace Critical.DualTower
open Virtual
variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r n : ℕ}
    (T : DualTower i r) (w : WordSum n)

theorem restricted_larger (hg : 1 < Fintype.card (G n)) :
    Nat.card (K (T.V w)) < Nat.card (restrictedK (T.V w)) := by
  haveI := T.critical_finite w
  rw [restricted_card _ (T.V_top w)]
  exact lt_mul_of_one_lt_left Nat.card_pos hg

end Critical.DualTower
