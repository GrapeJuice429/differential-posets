import DesignFullScale

/-!
# Changing the residue of a clique design

We start with a fixed boundary B and arbitrarily many copies of a
finite set U. The blocks will fill all pairs between the boundary and
the copies. We can decide once, in one copy, to fill a prescribed
graph on B at the same time.
-/
namespace TorsionRealization.Design.Residue
open scoped Classical
noncomputable section
variable {B U : Type} {d : ℕ}

def blend (X : B → B → Prop) (P : B → U → Prop) (Y : U → U → Prop) :
    B ⊕ U → B ⊕ U → Prop
  | .inl a, .inl b => X a b
  | .inl b, .inr u => P b u
  | .inr u, .inl b => P b u
  | .inr u, .inr v => Y u v

abbrev empty {I J : Type} (_ : I) (_ : J) : Prop := False
abbrev allPairs {I J : Type} (_ : I) (_ : J) : Prop := True

structure Switch (d : ℕ) (X : B → B → Prop) (P : B → U → Prop)
    (Y : U → U → Prop) : Prop where
  off : Has d (blend empty P Y)
  on : Has d (blend X P Y)

structure Admissible (d : ℕ) [Fintype B] (X : B → B → Prop) : Prop where
  sep : ∀ b c, X b c → b ≠ c
  sym : ∀ b c, X b c → X c b
  deg : ∀ b, d-1 ∣ hits (X b)
  total : d*(d-1) ∣ ∑ b, hits (X b)

end
end TorsionRealization.Design.Residue
