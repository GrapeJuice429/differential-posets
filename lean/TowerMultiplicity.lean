import TowerWordAction
import TowerLinear

/-! # Multiplicity-free branching in infinite dual towers -/
namespace Critical
open Gaetz Characters Virtual
open scoped Classical

variable {H : Type} [Group H] [Fintype H]

theorem abelian_iff_classes :
    (∀ x y : H, x*y=y*x) ↔ Nat.card (ConjClasses H) = Fintype.card H := by
  letI : Finite (ConjClasses H) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI := Fintype.ofFinite (ConjClasses H)
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro h
    have inj : Function.Injective (ConjClasses.mk : H → ConjClasses H) := by
      intro x y eq
      obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
      rwa [h g x,mul_inv_cancel_right] at hg
    exact (Fintype.card_congr (Equiv.ofBijective _ ⟨inj,ConjClasses.mk_surjective⟩)).symm
  · intro e x y
    have inj := ((Fintype.bijective_iff_surjective_and_card
      (ConjClasses.mk : H → ConjClasses H)).mpr ⟨ConjClasses.mk_surjective,e.symm⟩).1
    exact inj (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (isConj_iff.mpr ⟨y,by group⟩))

theorem abelian_iff_degrees :
    (∀ x y : H, x*y=y*x) ↔ ∀ χ : IrreducibleCharacter H, charDegree χ = 1 := by
  rw [abelian_iff_classes,← card_irreducibles,Nat.card_eq_fintype_card]
  constructor
  · intro h χ
    have s : (∑ _ : IrreducibleCharacter H, 1) = ∑ ψ : IrreducibleCharacter H, charDegree ψ^2 :=
      by rw [sum_degree_squares]; simpa using h
    have eq := (Finset.sum_eq_sum_iff_of_le (f := fun _ : IrreducibleCharacter H => 1)
      (g := fun ψ => charDegree ψ^2) (s := Finset.univ) fun ψ _ =>
        pow_pos (charDegree_pos ψ) 2).mp s χ (Finset.mem_univ _)
    nlinarith
  · intro h
    simpa [h] using (sum_degree_squares (G := H))

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

/-- Equivalently every irreducible restriction has multiplicities zero or one. -/
def MultiplicityFree (i : ∀ n, G n →* G (n+1)) : Prop :=
  ∀ n χ ψ, multiplicity (i n) ψ χ ≤ 1

theorem DualTower.multiplicity_free_iff (T : DualTower i r) :
    MultiplicityFree i ↔ ∀ x y : G 1, x*y=y*x := by
  rw [abelian_iff_degrees]
  constructor
  · intro h ψ
    have eq : multiplicity (i 0) ψ (trivialChar _) = charDegree ψ := by
      apply Int.cast_injective (α := ℂ)
      rw [multiplicity_cast, branching_zero _ T.bottom,charDegree_one,Int.cast_natCast]
    have u := h 0 (trivialChar _) ψ
    rw [eq] at u
    have := charDegree_pos ψ
    omega
  · intro h n χ ψ
    rw [T.labeling.entry]
    by_cases le : (T.labeling.labels n χ).val ≤ (T.labeling.labels (n+1) ψ).val
    · obtain ⟨j,hj⟩ := Young.exists_edge le (by simp)
      rw [Young.weight_edge _ hj, Labeling.d,h,Nat.cast_one]
    rw [Young.weight_zero _ le]
    exact zero_le_one

theorem Standard.multiplicity_free_iff :
    MultiplicityFree (stdIncl H) ↔ ∀ x y : H, x*y=y*x := by
  rw [(Standard.tower H).multiplicity_free_iff,abelian_iff_classes,Standard.colors,
    Standard.first,abelian_iff_classes]

end Critical
