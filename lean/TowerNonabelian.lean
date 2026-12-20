import TowerOrbitExamples
import CritExamples

/-!
# Two branching graphs with identical critical groups

At the very first level the two towers of §7 have different edge
multiplicities. Their orders and numbers of classes agree, giving
isomorphic critical groups for every permitted rank and word sum.
-/
namespace Critical.Orbit
open Gaetz Virtual Examples

theorem dihedral_colors : Nat.card (ConjClasses (DihedralGroup 16)) = 11 := by
  obtain ⟨e,_⟩ := dihedral_degrees
  rw [← Characters.card_irreducibles,← Nat.card_congr e,Nat.card_fin]

theorem hol_colors : Nat.card (ConjClasses Hol) = 11 := by
  obtain ⟨e,_⟩ := hol_degrees
  rw [← Characters.card_irreducibles,← Nat.card_congr e,Nat.card_fin]

private theorem first_edge {H : Type} [Group H] [Fintype H] (χ : IrreducibleCharacter H) :
    branching (stdIncl H 0) (trivialChar _) (charEquiv (Standard.firstEquiv H) χ) =
      (charDegree χ : ℂ) := by
  rw [branching_zero _ (Standard.bottom H),← charDegree_one]
  change χ.val ((Standard.firstEquiv H).symm 1) = _
  rw [map_one]

theorem different_branching :
    ¬ ∃ e : IrreducibleCharacter (Wreath (DihedralGroup 16) 1) ≃
        IrreducibleCharacter (Wreath Hol 1),
        ∀ ψ, branching (stdIncl (DihedralGroup 16) 0) (trivialChar _) ψ =
          branching (stdIncl Hol 0) (trivialChar _) (e ψ) := by
  rintro ⟨e,he⟩
  let d := charEquiv (Standard.firstEquiv (DihedralGroup 16))
  let h := charEquiv (Standard.firstEquiv Hol)
  apply distinct_degrees
  refine ⟨(d.trans e).trans h.symm, fun χ => ?_⟩
  have edge := first_edge (h.symm (e (d χ)))
  change branching (stdIncl Hol 0) (trivialChar _) (h (h.symm (e (d χ)))) = _ at edge
  rw [h.apply_symm_apply,← he,first_edge] at edge
  exact_mod_cast edge

theorem same_groups {n : ℕ} (w : WordSum n) :
    Nonempty (K (Standard.V (DihedralGroup 16) w) ≃ₗ[ℤ] K (Standard.V Hol w)) :=
  Standard.depends_only _ w _ (dihedral_order.trans hol_order.symm)
    (dihedral_colors.trans hol_colors.symm)

theorem square_examples :
    Nonempty (K (Standard.V (DihedralGroup 16) (squareSum 1)) ≃ₗ[ℤ] ThirtyTwo) ∧
    Nonempty (K (Standard.V Hol (squareSum 1)) ≃ₗ[ℤ] ThirtyTwo) :=
  ⟨group_thirty_two _ dihedral_order dihedral_colors,group_thirty_two _ hol_order hol_colors⟩

end Critical.Orbit
