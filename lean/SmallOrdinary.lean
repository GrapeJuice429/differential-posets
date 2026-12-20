import BlocksAssembly
import Mathlib.Data.Nat.Lattice

/-!
# The first four ranks of an arbitrary ordinary differential poset

Every nonminimal vertex has a lower cover. This follows by maximizing height
among its strict predecessors. In particular the bottom incidence column
consists entirely of ones, and the first three incidence maps give a
`Prefix` without any assumptions on later ranks.
-/

namespace TorsionRealization
noncomputable section
open Differential Finset
open scoped Classical

variable {r : ℕ} {p : ℕ → ℕ} {X : Type*} [PartialOrder X] (o : Ordinary r p X)

/-- The integral up matrix, indexed just as in the definition of the poset. -/
def upZ (n : ℕ) : Matrix (Fin (p (n + 1))) (Fin (p n)) ℤ :=
  incidence fun i j => o.level n j ⋖ o.level (n + 1) i

theorem upZ_cast (n : ℕ) (i : Fin (p (n + 1))) (j : Fin (p n)) :
    (upZ o n i j : ℚ) = o.incidence n i j := by
  simp [upZ, incidence, Ordinary.incidence]

theorem ordinary_predecessor (n : ℕ) (x : X) (hx : o.height x = n + 1) :
    ∃ i, o.level n i ⋖ x := by
  let s := {k : ℕ | ∃ y, y < x ∧ o.height y = k}
  obtain ⟨z, hz, hleast⟩ := o.least
  have hne : z ≠ x := by
    intro he
    subst z
    omega
  have hs : s.Nonempty := ⟨0, z, lt_of_le_of_ne (hleast x) hne, hz⟩
  have hb : BddAbove s := by
    refine ⟨o.height x, ?_⟩
    rintro k ⟨y, hy, rfl⟩
    exact (o.increasing y x hy).le
  obtain ⟨y, hy, he⟩ := Nat.sSup_mem hs hb
  have hc : y ⋖ x := by
    refine ⟨hy, ?_⟩
    intro w hyw hwx
    have hm : o.height w ≤ sSup s := le_csSup hb ⟨w, hwx, rfl⟩
    exact (o.increasing y w hyw).not_ge (hm.trans_eq he.symm)
  have hny : o.height y = n := by
    have := o.graded y x hc
    omega
  obtain ⟨i, rfl⟩ := o.exhaustive n y hny
  exact ⟨i, hc⟩

theorem ordinary_up_rows (n : ℕ) : Differential.Splice.Rows (o.incidence n) := by
  intro i
  obtain ⟨j, hj⟩ := ordinary_predecessor o n _ (o.height_level (n + 1) i)
  exact ⟨j, by simp [Ordinary.incidence, hj]⟩

theorem ordinary_bottom (i : Fin (p 1)) (j : Fin (p 0)) : o.incidence 0 i j = 1 := by
  obtain ⟨k, hk⟩ := ordinary_up_rows o 0 i
  have he : j = k := Fin.ext (by
    have h₁ := j.isLt
    have h₂ := k.isLt
    have := o.singleton
    omega)
  rwa [he]

include o in
theorem ordinary_points : p 1 = r := by
  let j : Fin (p 0) := ⟨0, by rw [o.singleton]; exact Nat.zero_lt_one⟩
  have h := o.first j j
  simp [ordinary_bottom] at h
  exact h

/-- Every actual ordinary poset satisfies the matrix hypotheses for the
small-parameter exclusions. -/
theorem ordinary_prefix : Prefix r (upZ o 1) (upZ o 2) where
  pos := o.positive
  points := (Fintype.card_fin _).trans (ordinary_points o)
  lines := incidence_binary _
  blocks := incidence_binary _
  lines_nonempty := by
    intro i
    obtain ⟨j, hj⟩ := ordinary_up_rows o 1 i
    exact ⟨j, (upZ_cast o _ _ _).trans hj⟩
  blocks_nonempty := by
    intro i
    obtain ⟨j, hj⟩ := ordinary_up_rows o 2 i
    exact ⟨j, (upZ_cast o _ _ _).trans hj⟩
  stars i j := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_mul, upZ_cast, Int.cast_add, Int.cast_one,
      apply_ite Int.cast, Int.cast_natCast, Int.cast_zero]
    simpa [ordinary_bottom, o.singleton] using o.step 0 i j
  gram i j := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_mul, upZ_cast, Int.cast_add,
      apply_ite Int.cast, Int.cast_natCast, Int.cast_zero]
    exact o.step 1 i j

end
end TorsionRealization
