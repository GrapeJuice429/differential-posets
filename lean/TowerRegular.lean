import TowerCritical

/-!
# The integral regular direction

Under the strict top-character condition, the dimensions of virtual
representations killed by the Laplacian form exactly |G|ℤ. The
multiplicity of the trivial character detects the integer coefficient.
-/
noncomputable section
namespace Critical.Virtual
open Gaetz
open scoped Classical

variable {G : Type} [Group G] [Fintype G] (x : Virtual G)

lemma laplacian_character (y : Virtual G) (g : G) :
    character (laplacian x y) g =
      (character x 1 - character x g) * character y g := by
  rw [laplacian_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_sub,map_smul,character_mulBy,Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,
    dimension_eq,Pi.mul_apply,sub_mul]

theorem regular_direction :
    ∃ z : Virtual G, laplacian x z = 0 ∧ dimension z = Fintype.card G := by
  obtain ⟨m,s,h⟩ := regular_character_decomposition G
  let z := ∑ i : Fin m, basis (s i)
  have e (g : G) : character z g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
    simp only [z,map_sum,Finset.sum_apply,character_basis,← h]
  refine ⟨z,?_,?_⟩
  · apply character_injective
    funext g
    rw [laplacian_character,e,map_zero,Pi.zero_apply]
    split
    · subst g
      simp
    simp
  · apply Int.cast_injective (α := ℂ)
    rw [dimension_eq,e,if_pos rfl,Int.cast_natCast]

theorem dimension_ker (top : ∀ g : G, character x g = character x 1 → g = 1)
    (y : Virtual G) (hy : laplacian x y = 0) :
    dimension y = Fintype.card G * y (trivialChar G) := by
  have off (g : G) (hg : g ≠ 1) : character y g = 0 := by
    have h := laplacian_character x y g
    rw [hy,map_zero,Pi.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (fun eq => hg (top _ (sub_eq_zero.mp eq).symm))
  have e := character_pair y (trivialChar G)
  rw [characterPair, Finset.sum_eq_single 1] at e
  · change character y 1 * (1 : ℂ) / _ = _ at e
    rw [mul_one,div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at e
    apply Int.cast_injective (α := ℂ)
    rw [dimension_eq,e,Int.cast_mul,Int.cast_natCast,mul_comm]
  · intro g _ hg
    rw [off g hg,zero_mul]
  simp

end Critical.Virtual
