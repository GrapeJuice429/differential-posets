import TowerCritical
import CritInduced

/-! # Rectangular transpose and trivial-character restriction -/

noncomputable section
namespace Critical.DualTower
open Virtual
open scoped Classical Matrix

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r n m : ℕ} (T : DualTower i r)

theorem up_matrix (n : ℕ) : LinearMap.toMatrix' (T.system.U n) = multiplicity (i n) := by
  ext ψ χ
  rw [LinearMap.toMatrix'_apply]
  rw [show (fun j' => if j' = χ then (1 : ℤ) else 0) = Pi.single χ 1 from
    funext fun _ => (Pi.single_apply _ _ _).symm]
  change (multiplicity (i n)).mulVecLin (Pi.single χ 1) ψ = _
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

theorem lower_transpose (h : m ≤ n) :
    T.system.lower h = (LinearMap.toMatrix' (T.system.raise h))ᵀ.mulVecLin := by
  induction n,h using Nat.le_induction with
  | base =>
    rw [System.lower_self,System.raise_self,LinearMap.toMatrix'_id,Matrix.transpose_one,
      Matrix.mulVecLin_one]
  | succ n h ih =>
    rw [System.lower_succ _ h,System.raise_succ _ h,LinearMap.toMatrix'_comp,
      Matrix.transpose_mul,Matrix.mulVecLin_mul,ih,T.up_matrix]
    rfl

theorem downPower_transpose (n k : ℕ) :
    T.system.downPower n k = (LinearMap.toMatrix' (T.system.upPower n k))ᵀ.mulVecLin :=
  T.lower_transpose _

theorem lower_unit (h : m ≤ n) : T.system.lower h (unit (G n)) = unit (G m) := by
  induction n,h using Nat.le_induction with
  | base => rw [System.lower_self]; rfl
  | succ n h ih =>
    have he : T.system.D n (unit (G (n+1))) = unit (G n) := by
      apply character_injective
      change character (res _ _) = _
      rw [character_res,character_unit,character_unit]
      rfl
    rw [System.lower_succ _ h,LinearMap.comp_apply,he,ih]

theorem downPower_unit (n k : ℕ) :
    T.system.downPower n k (unit (G n)) = unit (G (n-k)) := T.lower_unit _

end Critical.DualTower
