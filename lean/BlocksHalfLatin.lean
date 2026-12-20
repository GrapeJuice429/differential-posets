import BlocksSteiner
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Fin.Basic

/-!
# The half-idempotent commutative Latin square for Skolem's construction

Relabel the entries in the addition table of ℤ/(2m) by sending the
even residues to the lower half, and the odd residues to the upper half.
The operation is used through its left translations, which are bijections.
-/
namespace TorsionRealization.Skolem
open scoped Classical
noncomputable section

structure Half (Q : Type) where
  row : Q → Equiv.Perm Q
  comm : ∀ x y, row x y = row y x
  low : Q → Prop
  twin : Q → Q
  opposite : ∀ x, low (twin x) ↔ ¬low x
  invol : ∀ x, twin (twin x) = x
  diagL : ∀ x, low x → row x x = x
  diagH : ∀ x, ¬low x → row x x = twin x

variable {m : ℕ}
abbrev Alphabet (m : ℕ) := Fin (2*m)

def relabel (x : Alphabet m) : Alphabet m :=
  if x.val % 2 = 0 then ⟨x.val / 2, by omega⟩ else ⟨m + x.val / 2, by omega⟩

lemma relabel_inj : Function.Injective (relabel (m := m)) := by
  intro x y h
  apply Fin.ext
  have p := congrArg Fin.val h
  unfold relabel at p
  split_ifs at p <;> simp only at p <;> omega

def twin (x : Alphabet m) : Alphabet m :=
  if h : x.val < m then ⟨x.val + m,by omega⟩ else ⟨x.val - m,by omega⟩

lemma lower_twin (x : Alphabet m) : (twin x).val < m ↔ ¬x.val < m := by
  unfold twin
  split <;> simp only <;> omega

lemma twin_twin (x : Alphabet m) : twin (twin x) = x := by
  apply Fin.ext
  by_cases h : x.val < m
  · rw [twin,dif_neg (fun e => ((lower_twin x).mp e) h)]
    simp [twin,h]
  · rw [twin,dif_pos ((lower_twin x).mpr h)]
    simp [twin,h,Nat.sub_add_cancel (le_of_not_gt h)]

lemma lower (x : Alphabet m) (h : x.val < m) : relabel (x+x) = x := by
  apply Fin.ext
  have he : (x+x).val = x.val + x.val := by rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
  unfold relabel
  split <;> simp only <;> omega

lemma upper (x : Alphabet m) (h : ¬x.val < m) : relabel (x+x) = twin x := by
  apply Fin.ext
  have he : (x+x).val = x.val + x.val - 2*m := by
    rw [Fin.val_add,Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold relabel twin
  rw [dif_neg h]
  split <;> simp only <;> omega

def square (m : ℕ) [NeZero m] : Half (Alphabet m) where
  row x := Equiv.ofBijective (fun y => relabel (x+y))
    (Finite.injective_iff_bijective.mp fun _ _ e => add_left_cancel (relabel_inj e))
  comm x y := congrArg relabel (add_comm x y)
  low x := x.val < m
  twin := twin
  opposite := lower_twin
  invol := twin_twin
  diagL := lower
  diagH := upper

end
end TorsionRealization.Skolem
