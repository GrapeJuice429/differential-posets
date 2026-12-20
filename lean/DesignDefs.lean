import BlocksPartition

/-!
# Finite clique decompositions

A packing is a uniform family with no repeated unordered pair. Its shadow
is the graph of covered pairs. The definitions keep the vertices abstract,
so the final point constructions are independent of the finite-field models.
-/
namespace TorsionRealization.Design
open Finset
open scoped Classical
noncomputable section
variable {V I : Type}

/-- The graph of pairs covered by a set of blocks. -/
def shadow (F : Finset (Finset V)) (x y : V) : Prop :=
  x ≠ y ∧ ∃ b ∈ F, x ∈ b ∧ y ∈ b

/-- Uniform blocks of size d with disjoint edge sets. -/
structure Pack (d : ℕ) (F : Finset (Finset V)) : Prop where
  size : ∀ b ∈ F, b.card = d
  linear : ∀ ⦃x y : V⦄, x ≠ y → ∀ ⦃b c⦄, b ∈ F → c ∈ F →
    x ∈ b → y ∈ b → x ∈ c → y ∈ c → b = c

def Has (d : ℕ) (R : V → V → Prop) : Prop :=
  ∃ F : Finset (Finset V), Pack d F ∧ ∀ x y, shadow F x y ↔ R x y

/-- Place a graph on the image of an injection. -/
def along (e : I ↪ V) (R : I → I → Prop) (x y : V) : Prop :=
  ∃ i j, e i = x ∧ e j = y ∧ R i j

/-- A disjoint union of copies of R on J × I. -/
def copies (J : Type) (R : I → I → Prop) (x y : J × I) : Prop :=
  x.1 = y.1 ∧ R x.2 y.2

/-- Data for removing a specified graph by replacing some clique blocks. -/
structure Absorber (d : ℕ) (R : I → I → Prop) where
  V : Type
  [fin : Fintype V]
  mark : I ↪ V
  before : Finset (Finset V)
  after : Finset (Finset V)
  packed : Pack d before
  replaced : Pack d after
  contains : ∀ x y, along mark R x y → shadow before x y
  remove : ∀ x y, shadow after x y ↔ shadow before x y ∧ ¬ along mark R x y

attribute [instance] Absorber.fin

/-- Pile the removed copies on one half of the g ordinary vertices,
leaving one additional vertex unused by the holes. -/
def HalfCovered (d g : ℕ) [Fintype I] (R : I → I → Prop) : Prop :=
  ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (e : J × I ↪ V),
    Fintype.card V = g+1 ∧ 2 * (Fintype.card J * Fintype.card I) = g ∧
    Has d (fun x y => x ≠ y ∧ ¬ along e (copies J R) x y)

end
end TorsionRealization.Design
