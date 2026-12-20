import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The cokernels and marked pairings of the realization theorem

The integer matrices act on columns. These are the actual module quotients and
their subgroups of elements of finite additive order.
-/

namespace TorsionRealization

open Matrix
noncomputable section

variable {B V : Type*}

/-- Integral cokernel of a rectangular matrix. -/
abbrev Cok [Fintype V] (C : Matrix B V ℤ) :=
  (B → ℤ) ⧸ LinearMap.range C.mulVecLin

/-- The torsion subgroup of the integral cokernel. -/
abbrev TorCok [Fintype V] (C : Matrix B V ℤ) :=
  ↥(AddCommGroup.torsion (Cok C))

/-- The generator indexed by a column, in the cokernel of the transpose. -/
def cls [Fintype B] [DecidableEq V] (C : Matrix B V ℤ) (v : V) : Cok Cᵀ :=
  Submodule.Quotient.mk (Pi.single v 1)

/-- The rational circle, i.e. the additive group of rationals modulo integers. -/
abbrev QZ := AddCircle (1 : ℚ)

/-- A symmetric perfect pairing with a specified self-annihilating subgroup.
Finiteness of the ambient abelian group will be imposed separately. -/
structure Marked (G : Type*) [AddCommGroup G] where
  form : G →+ G →+ QZ
  symm : ∀ x y, form x y = form y x
  perfect : Function.Bijective form
  H : AddSubgroup G
  self_perp : ∀ x, x ∈ H ↔ ∀ y : H, form x y = 0

/-- An isometry carries the specified subgroup onto the specified subgroup. -/
structure Isometry {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (X : Marked G) (Y : Marked G') extends G ≃+ G' where
  pairing : ∀ x y, Y.form (toAddEquiv x) (toAddEquiv y) = X.form x y
  marked : ∀ x, toAddEquiv x ∈ Y.H ↔ x ∈ X.H

end

end TorsionRealization
