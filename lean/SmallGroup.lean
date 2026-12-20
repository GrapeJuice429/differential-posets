import SmallAnnihilation

/-!
# Recognizing the groups of order two and three from solutions

When every torsion element is killed by a single prime, uniqueness of a
nonzero modular solution, up to sign for three, identifies the group
itself. We use the actual kernel isomorphism, with no cardinality test
on the presented cokernel.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

namespace Small
variable {G : Type*} [AddCommGroup G] {n : ℕ}

def generate (x : G) (hx : n • x = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom _ x, by rw [zmultiplesHom_apply, natCast_zsmul]; exact hx⟩

@[simp] theorem generate_one (x : G) (hx : n • x = 0) : generate x hx 1 = x := by
  rw [← Int.cast_one (R := ZMod n), generate, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]

theorem binary_equiv {x : G} (hx : x ≠ 0) (ht : (2 : ℕ) • x = 0)
    (hu : ∀ y : G, y ≠ 0 → y = x) : Nonempty (G ≃+ ZMod 2) := by
  refine ⟨(AddEquiv.ofBijective (generate x ht) ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro t h
    by_contra hn
    have ht' : t = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hn
    exact hx (by simpa [ht'] using h)
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]⟩
    · exact ⟨1, by rw [hu y hy, generate_one]⟩

theorem ternary_equiv {x : G} (hx : x ≠ 0) (ht : (3 : ℕ) • x = 0)
    (hu : ∀ y : G, y ≠ 0 → y = x ∨ y = -x) : Nonempty (G ≃+ ZMod 3) := by
  refine ⟨(AddEquiv.ofBijective (generate x ht) ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro t h
    by_contra hn
    rcases (by decide : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = -1) t hn with rfl | rfl <;>
      exact hx (by simpa using h)
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]⟩
    rcases hu y hy with rfl | rfl
    · exact ⟨1, generate_one _ _⟩
    · exact ⟨-1, by rw [map_neg, generate_one]⟩

theorem subsingleton_of_zero (h : ∀ x : G, x = 0) : Subsingleton G :=
  ⟨fun x y => (h x).trans (h y).symm⟩

end Small

namespace Prefix
open Small

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] [DecidableEq P] [DecidableEq V]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} {r : ℕ} (h : Prefix r D C)

include h

theorem binary_group (h2 : ∀ x : TorCok C, (2 : ℕ) • x = 0)
    (hu : ∀ a b : V → ZMod 2, (ofPrefix h).Solution a → (ofPrefix h).Solution b →
      a ≠ 0 → b ≠ 0 → a = b) (hn : ¬Subsingleton (TorCok C)) :
    Nonempty (TorCok C ≃+ ZMod 2) := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt subsingleton_of_zero hn)
  have hp : 0 < 2 := by decide
  refine binary_equiv hx (h2 x) ?_
  intro y hy
  apply (h.solutionOf_eq hp (h2 y) (h2 x)).mp
  exact hu _ _ (h.solutionOf_valid hp y (h2 y)) (h.solutionOf_valid hp x (h2 x))
    (mt (h.solutionOf_zero hp y (h2 y)).mp hy) (mt (h.solutionOf_zero hp x (h2 x)).mp hx)

theorem ternary_group (h3 : ∀ x : TorCok C, (3 : ℕ) • x = 0)
    (hu : ∀ a b : V → ZMod 3, (ofPrefix h).Solution a → (ofPrefix h).Solution b →
      a ≠ 0 → b ≠ 0 → a = b ∨ a = -b) (hn : ¬Subsingleton (TorCok C)) :
    Nonempty (TorCok C ≃+ ZMod 3) := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt subsingleton_of_zero hn)
  have hp : 0 < 3 := by decide
  refine ternary_equiv hx (h3 x) ?_
  intro y hy
  exact (hu _ _ (h.solutionOf_valid hp y (h3 y)) (h.solutionOf_valid hp x (h3 x))
    (mt (h.solutionOf_zero hp y (h3 y)).mp hy) (mt (h.solutionOf_zero hp x (h3 x)).mp hx)).imp
      (h.solutionOf_eq hp (h3 y) (h3 x)).mp (h.solutionOf_neg hp (h3 y) (h3 x)).mp

end Prefix
end
end TorsionRealization
