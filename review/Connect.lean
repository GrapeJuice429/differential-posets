import TorsionRealization
import CriticalGroups
import RankDifferences

open TorsionRealization Matrix
open scoped Critical
noncomputable section
namespace Independent
variable (H : Type) [Group H] [Fintype H] {n : ℕ} (w : Critical.WordSum n)
abbrev K := Critical.Virtual.K (Critical.Standard.V H w)

theorem merged :
    ∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Differential.Ordinary r p X),
      Nonempty (TorCok (Direct.incidenceZ o 2) ≃+ K H w) ∧ Infinite X ∧
        ∀ m, p m + (m+1)/2 ≤ p (m+1) := by
  have fin : Finite (K H w) := (Critical.Standard.tower H).critical_finite w
  obtain ⟨r,p,X,po,o,eq⟩ := (up_torsion_iff (K H w)).mpr fin
  exact ⟨r,p,X,po,o,eq,Paper.infinite_order o,o.gap_floor⟩

theorem gram :
    (∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Differential.Ordinary r p X),
      Nonempty (TorCok (Direct.incidenceZ o 2 * (Direct.incidenceZ o 2)ᵀ) ≃+ K H w))
    ↔ IsSquare (Nat.card (K H w)) := by
  have fin : Finite (K H w) := (Critical.Standard.tower H).critical_finite w
  exact (gram_torsion_iff (K H w)).trans (and_iff_right fin)
#print axioms merged
#print axioms gram
end Independent
end
