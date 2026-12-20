import TowerStructure
import TowerModels
import TowerWalk
import CritCritical

/-!
# Word actions on the whole representation ring

At each conjugacy class, induction after restriction multiplies character
values by the fixed-point count. The polynomial of a balanced walk therefore
computes the tensor multiplier and, at the identity, the dimension.
-/

noncomputable section
namespace Critical
open Gaetz Virtual Polynomial
open scoped Classical

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r n m : ℕ}

def fixedCount (i : ∀ n, G n →* G (n+1)) : ∀ n, G n → ℕ
  | 0 => fun _ => 0
  | n+1 => fixed (i n)

namespace DualTower
variable (T : DualTower i r)

include T in
theorem fixedCount_one (n : ℕ) : fixedCount i n 1 = r*n := by
  cases n with
  | zero => simp [fixedCount]
  | succ n => exact T.fixed_one_eq n

include T in
theorem fixedCount_lt (g : G n) (h : g ≠ 1) :
    ∃ j : ℕ, j < n ∧ fixedCount i n g = r*j := by
  cases n with
  | zero =>
    obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp T.bottom
    exact (h ((ha g).trans (ha 1).symm)).elim
  | succ n => exact T.fixed_value_lt n g h

theorem character_W (x : Virtual (G n)) (g : G n) :
    character (T.system.W n x) g = (fixedCount i n g : ℂ) * character x g := by
  cases n with
  | zero => simp [fixedCount]
  | succ n => exact coset_character (i n) (T.injective n) x g

theorem dimension_W (x : Virtual (G n)) :
    dimension (T.system.W n x) = (r : ℤ) * n * dimension x := by
  apply Int.cast_injective (α := ℂ)
  rw [dimension_eq,Int.cast_mul,Int.cast_mul,dimension_eq,T.character_W,T.fixedCount_one]
  push_cast
  rfl

theorem character_eval (f : ℤ[X]) (x : Virtual (G n)) (g : G n) :
    character (aeval (T.system.W n) f x) g =
      (↑(f.eval (fixedCount i n g) : ℤ) : ℂ) * character x g := by
  induction f using Polynomial.induction_on with
  | C c => rw [apply_const,map_smul,Pi.smul_apply,zsmul_eq_mul,eval_C]
  | add p q hp hq =>
    rw [_root_.map_add,LinearMap.add_apply,_root_.map_add,Pi.add_apply,hp,hq,
      eval_add,Int.cast_add,add_mul]
  | monomial k c ih =>
    rw [pow_succ',mul_left_comm,_root_.map_mul,aeval_X,Module.End.mul_apply,T.character_W,
      ih,eval_mul (p := X),eval_X,Int.cast_mul,Int.cast_natCast,mul_assoc]

theorem eval_tensor (f : ℤ[X]) :
    aeval (T.system.W n) f = mulBy (aeval (T.system.W n) f (unit (G n))) := by
  apply LinearMap.ext
  intro x
  apply character_injective
  funext g
  rw [character_mulBy,Pi.mul_apply,T.character_eval,T.character_eval,character_unit,
    Pi.one_apply,mul_one]

theorem walk_nonneg (p : Walk n m) {x : Virtual (G n)} (h : 0 ≤ x) :
    0 ≤ p.run T.system x := by
  induction p with
  | done => exact h
  | up p ih => exact ind_nonneg _ ih
  | down p ih => exact res_nonneg _ ih

/-- The representation obtained by applying the word sum to the trivial representation. -/
def V (w : WordSum n) : Virtual (G n) := w.run T.system (unit (G n))

theorem V_nonneg (w : WordSum n) : 0 ≤ T.V w := by
  unfold V WordSum.run
  rw [LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro j _
  rw [LinearMap.smul_apply,natCast_zsmul]
  exact nsmul_nonneg (T.walk_nonneg _ (unit_nonneg _)) _

theorem V_character (w : WordSum n) (g : G n) :
    character (T.V w) g = (↑((w.poly r).eval (fixedCount i n g) : ℤ) : ℂ) := by
  rw [V,WordSum.run_eq_aeval,T.character_eval,character_unit,Pi.one_apply,mul_one]

theorem V_dimension (w : WordSum n) :
    dimension (T.V w) = (w.poly r).eval ((r : ℤ)*n) := by
  apply Int.cast_injective (α := ℂ)
  rw [dimension_eq,T.V_character,T.fixedCount_one,Nat.cast_mul]

theorem V_action (w : WordSum n) : mulBy (T.V w) = w.run T.system := by
  rw [V,WordSum.run_eq_aeval]
  exact (T.eval_tensor _).symm

theorem V_top (w : WordSum n) (g : G n) (h : character (T.V w) g = character (T.V w) 1) :
    g = 1 := by
  by_contra hg
  obtain ⟨j,hj,he⟩ := T.fixedCount_lt g hg
  rw [T.V_character,T.V_character,T.fixedCount_one,he,Nat.cast_mul,Nat.cast_mul] at h
  exact (w.strict_top T.positive j hj).ne (Int.cast_injective h)

/-- Concrete finite-dimensional faithful matrix representation with the specified character. -/
theorem V_faithful (w : WordSum n) :
    ∃ (d : ℕ) (ρ : G n →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      (d : ℤ) = (w.poly r).eval ((r : ℤ)*n) ∧ Function.Injective ρ ∧
        ∀ g, character (T.V w) g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ) := by
  rw [← T.V_dimension]
  exact faithful_model _ (T.V_nonneg w) (T.V_top w)

end DualTower
end Critical
