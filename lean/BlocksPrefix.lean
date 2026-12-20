import Ordinary
import Chain
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# From a four-rank prefix to an ordinary differential poset

The first two nontrivial up maps may have any finite indexing types. The
reflection construction fixes their entries, allowing cokernel calculations
with the original indexing. This is the extension step of the local block test.
-/
open Differential Differential.Splice Differential.Chain
open Matrix Finset
namespace TorsionRealization

noncomputable section

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
variable {r : ℕ}

def ratInc (A : Matrix V P ℤ) (i : V) (j : P) : ℚ := A i j

/-- The all-ones bottom up map is implicit. -/
structure Prefix [DecidableEq P] [DecidableEq V] (r : ℕ) (D : Matrix V P ℤ)
    (C : Matrix B V ℤ) : Prop where
  pos : 0 < r
  points : Fintype.card P = r
  lines : Binary (ratInc D)
  blocks : Binary (ratInc C)
  lines_nonempty : Rows (ratInc D)
  blocks_nonempty : Rows (ratInc C)
  stars : ∀ i j, (∑ v, D v i * D v j) = 1 + if i = j then (r : ℤ) else 0
  gram : ∀ i j, (∑ b, C b i * C b j) = (∑ a, D i a * D j a) +
    if i = j then (r : ℤ) else 0

variable [DecidableEq P] [DecidableEq V]
variable {D : Matrix V P ℤ} {C : Matrix B V ℤ}

namespace Prefix
variable (h : Prefix r D C)
include h

theorem integer_gram : Cᵀ * C = D * Dᵀ + (r : ℤ) • (1 : Matrix V V ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, h.gram]

theorem injective : Function.Injective C.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [mulVecLin_apply] at hv
  have z : v ⬝ᵥ (Cᵀ * C) *ᵥ v = 0 := by
    rw [← mulVec_mulVec, hv, mulVec_zero, dotProduct_zero]
  rw [h.integer_gram, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_mulVec, ← vecMul_transpose,
    transpose_transpose] at z
  apply dotProduct_self_eq_zero.mp
  have nneg {I : Type} [Fintype I] (x : I → ℤ) : 0 ≤ x ⬝ᵥ x :=
    sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hr : 0 < (r : ℤ) := by exact_mod_cast h.pos
  have hs := nneg (v ᵥ* D)
  rw [smul_eq_mul] at z
  by_contra nv
  have hz := mul_pos hr (lt_of_le_of_ne (nneg v) (Ne.symm nv))
  linarith

theorem firstRel : Step (r : ℚ) (fun (_ : P) (_ : Fin 1) => (1 : ℚ)) (ratInc D) := by
  intro i j
  simp only [ratInc, mul_one, sum_const, card_univ, Fintype.card_fin, one_smul]
  exact_mod_cast h.stars i j

theorem secondRel : Step (r : ℚ) (ratInc D) (ratInc C) := by
  intro i j
  unfold ratInc
  exact_mod_cast h.gram i j

theorem bottomRel : Step (r : ℚ) bottom.M (fun (_ : P) _ => 1) := by
  intro i j
  have he : i = j := Subsingleton.elim (α := Fin 1) _ _
  subst j
  simp [bottom, h.points]

end Prefix

namespace Reflection

/-- The transpose followed by r identity blocks. -/
def up (r : ℕ) (s : Slice) : s.Y ⊕ Fin r × s.X → s.X → ℚ
  | .inl j, i => s.M i j
  | .inr (_, x), i => if x = i then 1 else 0

theorem binary (r : ℕ) (s : Slice) : Binary (up r s) := by
  rintro (j | ⟨k,x⟩) i
  · exact s.binary _ _
  · by_cases h : x = i <;> simp [up, h]

theorem rows (r : ℕ) (s : Slice) : Rows (up r s) := by
  rintro (j | ⟨k,x⟩)
  · exact s.cols j
  · exact ⟨x, by simp [up]⟩

theorem step (r : ℕ) (s : Slice) : Step (r : ℚ) s.M (up r s) := by
  intro i j
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  by_cases h : i = j
  · simp [up, h]
  · simp [up, h, Ne.symm h]

def extend (hr : 0 < r) (s : Slice) : Slice :=
  attach (Nat.cast_pos.mpr hr) s (up r s) (binary r s) (step r s)

theorem size_extend (hr : 0 < r) (s : Slice) :
    size (extend hr s) = Fintype.card s.Y + r * size s := by
  simp [size, extend, Chain.attach]

end Reflection
end
end TorsionRealization
