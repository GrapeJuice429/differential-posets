import DesignGrid

/-!
# Preliminary clique decompositions for the design progression

Y consists of y+1 disjoint pairs. X, with its exceptional point removed,
consists of y+1 further points and y cells. Inside each rectangular array
we reserve the row and column pairs. The actual sign classes in §4
are defined separately in DesignSixDefs.lean.
-/
namespace TorsionRealization.Design

/-- Two ordinary cells share a reserved row or column. All pairs
involving the extra summand are available. -/
def withheld (d y : ℕ) (J : Type) :
    Fin (y+1) ⊕ (J × Cell d) → Fin (y+1) ⊕ (J × Cell d) → Prop
  | .inr x, .inr z => copies J Grid.hole x z
  | _, _ => False

-- Generate the common equations once, before the two independent
-- construction paths use them.
lemma withheld_grid (d y : ℕ) (J : Type) (x z : J × Cell d) :
    withheld d y J (.inr x) (.inr z) ↔ copies J Grid.hole x z := by
  simp [withheld]

lemma withheld_outside (d y : ℕ) (J : Type) (x : Fin (y+1)) (z) :
    ¬ withheld d y J (.inl x) z := by
  cases z <;> simp [withheld]

structure Input (d y : ℕ) : Prop where
  plain : Has d (fun x z : Fin (2*y + 1) => x ≠ z)
  paired : Has d (fun x z : Fin (y+1) × Bool => x.1 ≠ z.1)
  positive : ∃ (J : Type) (_ : Fintype J), Fintype.card (J × Cell d) = y ∧
    Has d (fun x z => x ≠ z ∧ ¬ withheld d y J x z)

end TorsionRealization.Design
