import BinaryCounts
import TorsionRelabel
import TorsionBinaryClasses
import SmallClassification

/-!
# From binary templates to actual ordinary posets

The generator-preserving relabeling retains the exact weight of the
kernel vector, and hence its complete marked isometry invariant.
-/
namespace TorsionRealization.Binary
open Finset Graph Matrix Differential
open scoped Classical
noncomputable section

variable {r w k : ℕ} {P : Type} [Fintype P] [DecidableEq P] {p : ℕ → ℕ}

/-- An ordinary poset on the specified rank sizes with up-map torsion
of order two and with the indicated binary kernel weight. -/
def Realizes (r : ℕ) (p : ℕ → ℕ) (w : ℕ) : Prop :=
  ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
    (e : Cok (upZ o 2)ᵀ ≃+ ZMod 2), Prefix.binaryWeight e = w

def ZeroOn (r : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
    Subsingleton (TorCok (upZ o 2)) ∧ Subsingleton (TorCok (upZ o 2 * (upZ o 2)ᵀ))

namespace Plan
variable (D : Plan r P)

theorem realize (live : D.live.Nonempty) (cost : ∑ i, D.save i = k)
    (wt : ∑ i ∈ D.live, (D.slots i).card = 2*w) : Realizes r (edgeRanks r k) w := by
  have ranks := D.ranks
  rw [cost] at ranks
  obtain ⟨X,po,o,_,b,c,_,hc,_⟩ := ranks.upZ
  obtain ⟨g,hg⟩ := Reindex.generators c b hc
  obtain ⟨e,he⟩ := D.identify live
  refine ⟨X,po,o,g.trans e,?_⟩
  have same (i) : Prefix.labels (g.trans e) (b i) = D.indicator i := by
    rw [Prefix.labels,AddEquiv.trans_apply,hg,he]
  have eq : Small.active (Prefix.labels (g.trans e)) = (Small.active D.indicator).image b := by
    ext i
    obtain ⟨i,rfl⟩ := b.surjective i
    simp [same]
  rw [Prefix.binaryWeight, eq, card_image_of_injective _ b.injective]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (D.weight.trans wt)

theorem zero (dead : D.live = ∅) (cost : ∑ i, D.save i = k) :
    ZeroOn r (edgeRanks r k) := by
  have ranks := D.ranks
  rw [cost] at ranks
  obtain ⟨X,po,o,_,_,_,_,_,_,⟨g⟩,_⟩ := ranks.upZ
  have h := D.trivial dead
  let t := g.trans (torCokTranspose D.layout.C D.layout.injective)
  have hu : Subsingleton (TorCok (upZ o 2)) :=
    ⟨fun x y => t.injective (h.elim _ _)⟩
  exact ⟨X,po,o,hu,(ordinary_prefix o).gram_subsingleton hu⟩

end Plan

variable (h : Realizes r p w)
include h

lemma Realizes.split (he : Even w) :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (TorCok (upZ o 2 * (upZ o 2)ᵀ) ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨X,po,o,e,rfl⟩ := h
  exact ⟨X,po,o,⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    (ordinary_prefix o).binary_even_group e he⟩

lemma Realizes.cyclic (ho : Odd w) :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (TorCok (upZ o 2 * (upZ o 2)ᵀ) ≃+ ZMod 4) := by
  obtain ⟨X,po,o,e,rfl⟩ := h
  exact ⟨X,po,o,⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    (ordinary_prefix o).binary_odd_group e ho⟩

lemma Realizes.isometry {G : Type*} [AddCommGroup G] {Y : Marked G}
    (hy : RankOne.HasResidue Y (w : ZMod 4)) :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧ Nonempty (Isometry (ordinaryMarked o) Y) := by
  obtain ⟨X,po,o,e,rfl⟩ := h
  have hx := RankOne.gram_residue _ (ordinary_prefix o).injective e
    (Small.binaryVector (Prefix.labels e)) (Small.binaryVector_cast _)
  rw [Small.binaryVector_norm, Int.cast_natCast] at hx
  exact ⟨X,po,o,⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    (RankOne.residue_classification hx hy).mpr rfl⟩

end
end TorsionRealization.Binary
