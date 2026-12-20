import DesignDefs

/-!
# Removing a prescribed graph on all but one point

The spare point will be shared by all groups when the seed is enlarged.
-/
namespace TorsionRealization.Design

def FullCovered (d g : ℕ) {I : Type} [Fintype I] (R : I → I → Prop) : Prop :=
  ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (e : J × I ↪ V),
    Fintype.card V = g+1 ∧ Fintype.card J * Fintype.card I = g ∧
    Has d (fun x y => x ≠ y ∧ ¬ along e (copies J R) x y)

end TorsionRealization.Design
