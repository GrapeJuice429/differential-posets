import TowerPencil

/-! # Equivalence of the fixed-basis and all-bases polynomial Smith criteria -/

noncomputable section
namespace Critical.Pencil
open Module Polynomial
open scoped Classical Matrix
variable {M I J : Type} [AddCommGroup M] [Fintype I] [Fintype J]
  (b : Basis I ℤ M) (d : Basis J ℤ M) (T : Module.End ℤ M)

theorem change_pencil (y : I → ℤ[X]) :
    changeBasis b d (pencil b T y) = pencil d T (changeBasis b d y) := by
  rw [← expand b y,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,map_smul,pencil_const,map_sub,map_smul,
    changeBasis_const,changeBasis_const,pencil_const]

theorem smith_in_basis :
    PolynomialSmith T ↔
    ∃ (K : Type) (_ : Fintype K) (P : K → ℤ[X]), (∀ i j, P i ∣ P j ∨ P j ∣ P i) ∧
      ∃ U V : (I → ℤ[X]) ≃ₗ[ℤ[X]] (K → ℤ[X]), ∀ y j, U (pencil b T y) j = P j * V y j := by
  constructor
  · rintro ⟨K,hK,P,hP,h⟩
    exact ⟨K,hK,P,hP,h I b⟩
  rintro ⟨K,hK,P,hP,U,V,h⟩
  refine ⟨K,hK,P,hP,?_⟩
  intro L hL f
  refine ⟨(changeBasis f b).trans U,(changeBasis f b).trans V,fun y j => ?_⟩
  rw [LinearEquiv.trans_apply,change_pencil,h]
  rfl
end Critical.Pencil
