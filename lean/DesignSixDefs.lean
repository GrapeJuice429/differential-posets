import DesignInput

/-!
# The graphs on the two sign classes in Section 4

In the negative class the first summand consists of pairs and the
second consists of columns of size 2d. Only those pairs within a part
are absent. On the positive side both rows and columns are withheld.
-/
namespace TorsionRealization.Design

abbrev Minus (d x : ℕ) (J : Type) := (Fin (x+1) × Bool) ⊕ (J × Cell d)

def negative (d x : ℕ) (J : Type) : Minus d x J → Minus d x J → Prop
  | .inl a, .inl b => a.1 ≠ b.1
  | .inr a, .inr b => (a.1, a.2.2) ≠ (b.1, b.2.2)
  | _, _ => True

lemma negative_pair (d x : ℕ) (J : Type) (a b : Fin (x+1) × Bool) :
    negative d x J (.inl a) (.inl b) ↔ a.1 ≠ b.1 := by simp [negative]

lemma negative_column (d x : ℕ) (J : Type) (a b : J × Cell d) :
    negative d x J (.inr a) (.inr b) ↔ (a.1, a.2.2) ≠ (b.1, b.2.2) := by simp [negative]

structure SixInput (d x : ℕ) : Prop where
  plain : Has d (fun a b : Fin (3*x + 1) => a ≠ b)
  positive : ∃ (J : Type) (_ : Fintype J), Fintype.card (J × Cell d) = 2*x ∧
    Has d (fun a b => a ≠ b ∧ ¬ withheld d x J a b)
  minus : ∃ (J : Type) (_ : Fintype J), Fintype.card (J × Cell d) = x ∧
    Has d (negative d x J)

end TorsionRealization.Design
