import TowerWeights
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.StarOrdered

/-! # Full column rank and positive definiteness on the Young graph -/
noncomputable section
namespace Critical.Young
open scoped Classical Matrix
variable {c : ℕ} {d : Fin c → ℕ} (hd : content d = 1)

include hd

theorem up_free (n : ℕ) : Module.Free ℤ (Level c (n+1) ⧸ LinearMap.range (up d n)) :=
  split_free (up_split hd n)

/-- The same integral left inverse works after extension of scalars. -/
theorem over_ring (R : Type*) [CommRing R] (n : ℕ) :
    ∃ B : Matrix (DiagramsAt c n) (DiagramsAt c (n+1)) R,
      B * (matrix d n).map (Int.castRingHom R) = 1 := by
  obtain ⟨L,hL⟩ := up_split hd n
  have e : LinearMap.toMatrix' L * matrix d n = 1 := by
    have he := congrArg LinearMap.toMatrix' hL
    rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at he
    have eq : LinearMap.toMatrix' (up d n) = matrix d n :=
      LinearMap.toMatrix'_toLin' _
    rwa [eq] at he
  refine ⟨(LinearMap.toMatrix' L).map (Int.castRingHom R),?_⟩
  rw [← Matrix.map_mul,e,Matrix.map_one _ (map_zero _) (map_one _)]

theorem up_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective ((matrix d n).map (Int.castRingHom R)).mulVec := by
  obtain ⟨B,hB⟩ := over_ring hd R n
  apply Function.LeftInverse.injective (g := B.mulVec)
  intro v
  rw [Matrix.mulVec_mulVec,hB,Matrix.one_mulVec]

/-- In particular this applies to every prime field. -/
theorem full_columns (R : Type*) [Field R] (n : ℕ) :
    ((matrix d n).map (Int.castRingHom R)).rank = ranks c n := by
  obtain ⟨B,hB⟩ := over_ring hd R n
  have bound := Matrix.rank_mul_le_right B ((matrix d n).map (Int.castRingHom R))
  rw [hB,Matrix.rank_one] at bound
  exact le_antisymm (Matrix.rank_le_card_width _) bound

theorem down_up_posDef (n : ℕ) :
    let U := (matrix d n).map (Int.castRingHom ℝ)
    (Uᵀ * U).PosDef := by
  intro U
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial U]
  exact Matrix.PosDef.conjTranspose_mul_self U (up_injective hd ℝ n)

end Critical.Young
