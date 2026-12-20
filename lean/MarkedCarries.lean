import TorsionTransfer

/-! # Transferring a marked pairing to the actual up matrices -/
namespace TorsionRealization
open Finset Function Matrix Differential
open scoped Classical
noncomputable section
variable {P V G : Type} [Fintype P] [Fintype V] [AddCommGroup G]
  {r : ℕ} {S : Stars r P V}

/-- Concrete realization of a marked target, with common vertex labels
and an explicit comparison to the up maps of the order. -/
def Carries (p : ℕ → ℕ) (L : Layout S) (Y : Marked G) : Prop :=
  ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
    (a : P ≃ Fin (p 1)) (b : V ≃ Fin (p 2)) (c : L.Top ≃ Fin (p 3)),
    (∀ i j, upZ o 0 i j = 1) ∧
    (∀ i j, upZ o 1 (b i) (a j) = S.D i j) ∧
    (∀ i j, upZ o 2 (c i) (b j) = L.C i j) ∧
    (∀ n, p (n+4) = p (n+2) + r * p (n+3)) ∧
    Nonempty (TorCok (upZ o 2) ≃+ Y.H) ∧
    Nonempty (Isometry (ordinaryMarked o) Y)

theorem OnRanks.carries {p : ℕ → ℕ} {L : Layout S} {Y : Marked G}
    (h : OnRanks p L) (f : Isometry (gramMarked L.C L.injective) Y) : Carries p L Y := by
  obtain ⟨X,po,o,a,b,c,h₁,h₂,hp,_,⟨g⟩⟩ := h.upZ
  let t := g.trans f
  refine ⟨X,po,o,a,b,c,?_,h₁,h₂,hp,
    ⟨(torMark _ (ordinary_prefix o).injective).trans t.markEquiv⟩,⟨t⟩⟩
  intro i j
  apply Int.cast_injective (α := ℚ)
  rw [upZ_cast,ordinary_bottom,Int.cast_one]

end
end TorsionRealization
