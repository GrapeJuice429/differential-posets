import Block

/-! An infinite ordinary 1-differential incidence system whose second difference
at every positive multiple of twelve is minus the rank size twelve steps back.
Every vertex above rank zero has a predecessor, so the transitive closure
of the covers gives a graded partially ordered set with a least element. -/

namespace Differential
open Chain

/-- No assumptions. The existential witness supplies all ranks and all matrices.
The second difference at rank 12j+12 is at most -112^j. -/
theorem negative_second_differences :
    ∃ (p : ℕ → ℕ) (A : ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ),
      p 0 = 1 ∧
      (∀ n i j, A n i j = 0 ∨ A n i j = 1) ∧
      (∀ n i, ∃ j, A n i j = 1) ∧
      (∀ i j, (∑ w, A 0 w i * A 0 w j) = if i=j then (1:ℚ) else 0) ∧
      (∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
        (∑ v, A n i v * A n j v) + if i=j then (1:ℚ) else 0) ∧
      (∀ j : ℕ, 112^j ≤ p (12*j) ∧
        iterDiff 2 (fun n => (p n : ℚ)) (12*j+12) = -(p (12*j) : ℚ)) := by
  refine ⟨fun n => size (chain twelve n), mat (chain twelve) (chain_next twelve (by decide)),
    ?_, mat_binary _ _, mat_rows _ _, mat_first _ _ (chain_zero twelve), mat_step _ _, ?_⟩
  · change size (chain twelve 0) = 1
    rw [chain_zero]
    exact Fintype.card_fin 1
  intro j
  refine ⟨chain_growth twelve (by decide) 112 (fun s => ?_) j, ?_⟩
  · rw [twelve_size12]
    exact Nat.le_add_right _ _
  let p := fun n => size (chain twelve n)
  have h : (p (12*j+12):ℚ) + p (12*j+10) + p (12*j) = 2 * p (12*j+11) := by
    have ht : p (12*j+12) + p (12*j+10) + p (12*j) = 2 * p (12*j+11) := by
      unfold p
      rw [chain_at twelve (by decide) j 12 (by decide),
          chain_at twelve (by decide) j 10 (by decide),
          chain_at twelve (by decide) j 11 (by decide),
          chain_ends twelve (by decide), twelve_size12, twelve_size10, twelve_size11]
      omega
    exact_mod_cast ht
  change ((p (12*j+12):ℚ) - p (12*j+11)) - (p (12*j+11) - (p (12*j+10):ℚ)) =
    -(p (12*j):ℚ)
  linarith only [h]

end Differential
