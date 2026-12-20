import TowerRing

/-! # Actual representations and faithfulness in irreducible coordinates -/

noncomputable section
namespace Critical.Virtual
open Gaetz
open scoped Classical
variable {G : Type} [Group G]

def IsActual (f : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    ∀ g, f g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)

theorem IsActual.zero : IsActual (0 : G → ℂ) :=
  ⟨0,1,by intro g; simp⟩

theorem IsActual.add {f g : G → ℂ} (hf : IsActual f) (hg : IsActual g) : IsActual (f + g) := by
  obtain ⟨a,R,hr⟩ := hf
  obtain ⟨b,S,hs⟩ := hg
  let T := Representation.prod (matrixRep R) (matrixRep S)
  refine ⟨_,basedMatrix T,fun x => ?_⟩
  rw [Pi.add_apply,hr,hs,← matrixRep_character,← matrixRep_character,based_trace]
  exact (LinearMap.trace_prodMap' (matrixRep R x) (matrixRep S x)).symm

theorem IsActual.nsmul {f : G → ℂ} (hf : IsActual f) (n : ℕ) : IsActual (n • f) := by
  induction n with
  | zero => rw [zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hf

theorem IsActual.sum {I : Type} {f : I → G → ℂ} (s : Finset I)
    (h : ∀ i, IsActual (f i)) : IsActual (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable [Fintype G]

/-- A virtual character is genuine exactly when its multiplicities are nonnegative. -/
theorem actual_iff_nonneg (x : Virtual G) : IsActual (character x) ↔ 0 ≤ x := by
  constructor
  · rintro ⟨d,R,hr⟩ χ
    obtain ⟨a,S,_,hs⟩ := unpackIrrep χ
    have he : character x = (matrixRep R).character :=
      funext fun g => (hr g).trans (matrixRep_character _ _).symm
    have hm := (character_pair x χ).symm
    rw [he,hs,← hom_characterPair] at hm
    have h : x χ = (Module.finrank ℂ ((matrixRep S).IntertwiningMap (matrixRep R)) : ℤ) :=
      by exact_mod_cast hm
    rw [h]
    exact Int.natCast_nonneg _
  intro h
  rw [← expand x,map_sum]
  apply IsActual.sum
  intro χ
  rw [map_smul,character_basis,← Int.toNat_of_nonneg (h χ),natCast_zsmul]
  exact IsActual.nsmul χ.property.1 _

theorem unit_nonneg (G : Type) [Group G] [Fintype G] : 0 ≤ unit G := by
  intro χ
  simp [unit,basis,Pi.single_apply]
  split <;> simp

theorem faithful_model (x : Virtual G) (hx : 0 ≤ x)
    (h : ∀ g, character x g = character x 1 → g = 1) :
    ∃ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      (d : ℤ) = dimension x ∧ Function.Injective ρ ∧
        ∀ g, character x g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨d,R,hr⟩ := (actual_iff_nonneg x).mpr hx
  refine ⟨d,R,?_,?_,hr⟩
  · apply Int.cast_injective (α := ℂ)
    rw [dimension_eq,hr]
    simp
  intro a b he
  apply mul_inv_eq_one.mp
  apply h
  rw [hr,hr,map_mul,map_inv,he,mul_inv_cancel,map_one]

end Critical.Virtual
