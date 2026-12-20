import TorsionReindex
import SmallOrdinary
import BlocksShared

/-!
# From labeled prefixes to the up matrices of actual ordinary posets

The row and column labels in `Occurs` and `OnRanks` produce integral
matrix identities. They induce isometries of the canonical marked
pairings and isomorphisms of up-map torsion. A prescribed target can
therefore be asserted on the original rank function of the poset.
-/

namespace TorsionRealization
noncomputable section
open Matrix Differential Function

variable {r : ℕ} {p : ℕ → ℕ} {X : Type*} [PartialOrder X]

/-- The actual marked pairing of the second up map of an ordinary poset. -/
def ordinaryMarked (o : Ordinary r p X) := gramMarked (upZ o 2) (ordinary_prefix o).injective

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} {S : Stars r P V} {L : Layout S}

omit [Fintype V] [Fintype B] in
theorem upZ_labels (o : Ordinary r p X) {n : ℕ}
    (f : B ≃ Fin (p (n + 1))) (e : V ≃ Fin (p n))
    (h : ∀ i j, o.incidence n (f i) (e j) = C i j) :
    ∀ i j, upZ o n (f i) (e j) = C i j := by
  intro i j
  apply Int.cast_injective (α := ℚ)
  rw [upZ_cast, h]

omit [Fintype P] in
theorem Occurs.upZ (h : Occurs r D C) (hC : Injective C.mulVecLin) :
    ∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
      (a : P ≃ Fin (p 1)) (b : V ≃ Fin (p 2)) (c : B ≃ Fin (p 3)),
      (∀ i j, upZ o 1 (b i) (a j) = D i j) ∧ (∀ i j, upZ o 2 (c i) (b j) = C i j) ∧
      (∀ n, p (n+4) = p (n+2) + r * p (n+3)) ∧
      Nonempty (TorCok (upZ o 2) ≃+ TorCok C) ∧
      Nonempty (Isometry (ordinaryMarked o) (gramMarked C hC)) := by
  obtain ⟨p, X, po, o, a, b, c, h₁, h₂, hp⟩ := h
  have hD' := upZ_labels o (n := 1) b a h₁
  have hC' := upZ_labels o (n := 2) c b h₂
  let f := Reindex.gram c b hC' hC (ordinary_prefix o).injective
  exact ⟨p, X, po, o, a, b, c, hD', hC', hp, ⟨f.upEquiv⟩, ⟨f⟩⟩

theorem OnRanks.upZ (h : OnRanks p L) :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
      (a : P ≃ Fin (p 1)) (b : V ≃ Fin (p 2)) (c : L.Top ≃ Fin (p 3)),
      (∀ i j, upZ o 1 (b i) (a j) = S.D i j) ∧ (∀ i j, upZ o 2 (c i) (b j) = L.C i j) ∧
      (∀ n, p (n+4) = p (n+2) + r * p (n+3)) ∧
      Nonempty (TorCok (upZ o 2) ≃+ TorCok L.C) ∧
      Nonempty (Isometry (ordinaryMarked o) (gramMarked L.C L.injective)) := by
  obtain ⟨X, po, o, a, b, c, _, h₁, h₂, hp⟩ := h
  have hD' := upZ_labels o (n := 1) b a h₁
  have hC' := upZ_labels o (n := 2) c b h₂
  let f := Reindex.gram c b hC' L.injective (ordinary_prefix o).injective
  exact ⟨X, po, o, a, b, c, hD', hC', hp, ⟨f.upEquiv⟩, ⟨f⟩⟩

theorem OnRanks.transfer {G : Type*} [AddCommGroup G] {Y : Marked G}
    (h : OnRanks p L) (f : Isometry (gramMarked L.C L.injective) Y) :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (TorsionRealization.upZ o 2) ≃+ Y.H) ∧ Nonempty (Isometry (ordinaryMarked o) Y) := by
  obtain ⟨X, po, o, _, _, _, _, _, _, _, ⟨g⟩⟩ := h.upZ
  let t := g.trans f
  exact ⟨X, po, o, ⟨(torMark _ (ordinary_prefix o).injective).trans t.markEquiv⟩, ⟨t⟩⟩

end
end TorsionRealization
