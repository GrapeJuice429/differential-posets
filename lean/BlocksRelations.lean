import BlocksAssembly
import TorsionDefs
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The presentation on the rank-two vertices

The relation attached to an upper vertex is the sum of the labels on
its lower covers. This file proves the universal property of this
presentation for the integral cokernel, including a criterion for an
explicit identification with a prescribed group.
-/
namespace TorsionRealization
open Finset Matrix
open scoped Classical
noncomputable section

namespace Presentation

variable {B V : Type} [Fintype B] [Fintype V]
variable {A : Type*} [AddCommGroup A] (C : Matrix B V ℤ)

/-- A labeling that satisfies each integral row relation. -/
def Rel (a : V → A) : Prop := ∀ b, (∑ v, C b v • a v) = 0

lemma Rel.zero {a : V → A} (h : Rel C a) (x : B → ℤ) :
    (Fintype.linearCombination ℤ a) (Cᵀ *ᵥ x) = 0 := by
  simp only [Fintype.linearCombination_apply, mulVec, dotProduct, transpose_apply, sum_smul]
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  simp_rw [mul_comm _ (x b), MulAction.mul_smul, ← smul_sum, h b, smul_zero]

def lift {a : V → A} (h : Rel C a) : Cok Cᵀ →+ A :=
  ((LinearMap.range Cᵀ.mulVecLin).liftQ (Fintype.linearCombination ℤ a)
    (by rintro _ ⟨x,rfl⟩; exact h.zero C x)).toAddMonoidHom

variable [DecidableEq V]

lemma lift_cls {a : V → A} (h : Rel C a) (v : V) : lift C h (cls C v) = a v := by
  change (Fintype.linearCombination ℤ a) (Pi.single v 1) = _
  simp [Fintype.linearCombination_apply, Pi.single_apply, ite_smul]

lemma sum_cls (z : V → ℤ) :
    (∑ v, z v • cls C v) = (LinearMap.range Cᵀ.mulVecLin).mkQ z := by
  have e : (∑ v, z v • (Pi.single v (1 : ℤ) : V → ℤ)) = z := by
    ext v
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  change (∑ v, z v • (LinearMap.range Cᵀ.mulVecLin).mkQ (Pi.single v 1)) = _
  conv => rhs; rw [← e, map_sum]
  simp only [map_smul]

theorem canonical : Rel C (cls C) := by
  intro b
  rw [sum_cls]
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨Pi.single b 1, ?_⟩
  rw [mulVecLin_apply, mulVec_single_one]
  rfl

/-- Cokernel elements are determined by their values on the vertices. -/
theorem ext {f g : Cok Cᵀ →+ A} (h : ∀ v, f (cls C v) = g (cls C v)) : f = g := by
  apply AddMonoidHom.ext
  intro y
  refine Submodule.Quotient.induction_on _ y ?_
  intro z
  change f ((LinearMap.range Cᵀ.mulVecLin).mkQ z) = g _
  rw [← sum_cls, map_sum]
  change _ = g ((LinearMap.range Cᵀ.mulVecLin).mkQ z)
  rw [← sum_cls, map_sum]
  simp_rw [map_zsmul, h]

theorem identify {a : V → A} (h : Rel C a) (gen : Function.Surjective a)
    (back : A →+ Cok Cᵀ) (hb : ∀ v, back (a v) = cls C v) :
    ∃ e : Cok Cᵀ ≃+ A, ∀ v, e (cls C v) = a v := by
  let f := lift C h
  have hleft : back.comp f = AddMonoidHom.id _ := by
    apply ext C
    intro v
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, lift_cls, hb]
  have hright : Function.Surjective f := by
    intro x
    obtain ⟨v,rfl⟩ := gen x
    exact ⟨cls C v, lift_cls _ _ _⟩
  have hi : Function.LeftInverse back f :=
    fun y => DFunLike.congr_fun hleft y
  exact ⟨AddEquiv.ofBijective f ⟨hi.injective, hright⟩, lift_cls C h⟩

end Presentation

namespace Layout

variable {P V : Type} [Fintype P] [Fintype V] {r : ℕ} {S : Stars r P V}
variable (A : Layout S) {G : Type*} [AddCommGroup G]

theorem rel_iff (f : V → G) :
    Presentation.Rel A.C f ↔ (∀ p, ∀ b ∈ A.family p, ∑ v ∈ b, f v = 0) ∧
      (∀ v, 0 < A.extra v → f v = 0) := by
  have step (b : A.Top) : (∑ v, A.C b v • f v) = ∑ v ∈ A.row b, f v := by
    have e : univ.filter (· ∈ A.row b) = A.row b := by ext; simp
    conv => rhs; rw [← e, sum_filter]
    simp [C, incidence, ite_smul]
  unfold Presentation.Rel
  simp_rw [step]
  constructor
  · intro h
    refine ⟨fun p b hb => h (.inl ⟨p, ⟨b,hb⟩⟩), ?_⟩
    intro v hv
    simpa [row] using h (.inr ⟨v,⟨0,hv⟩⟩)
  · rintro ⟨h,k⟩ (⟨p,b⟩ | ⟨v,i⟩)
    · exact h p b b.2
    · simpa [row] using k v (Nat.zero_lt_of_lt i.isLt)

lemma relation [DecidableEq V] (p) {b} (hb : b ∈ A.family p) : ∑ v ∈ b, cls A.C v = 0 :=
  ((A.rel_iff _).mp (Presentation.canonical _)).1 p b hb

lemma killed [DecidableEq V] (v) (h : 0 < A.extra v) : cls A.C v = 0 :=
  ((A.rel_iff _).mp (Presentation.canonical _)).2 v h

end Layout
end
end TorsionRealization
