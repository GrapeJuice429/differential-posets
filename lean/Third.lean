import Block2

/-! An infinite ordinary 2-differential incidence system with negative
third differences at every positive multiple of seven. -/
namespace Differential
open Chain

private theorem prev_le (j : ℕ) :
    Fintype.card (ends seven j).Y ≤ size (ends seven j) := by
  cases j with
  | zero => simp [ends, bottom, size]
  | succ j =>
    rw [ends, seven_prev, seven_size6, seven_size7]
    omega

/-- A matching counterexample at parameter two, with unbounded deficit. -/
theorem negative_third_differences :
    ∃ (p : ℕ → ℕ) (A : ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ),
      p 0 = 1 ∧
      (∀ n i j, A n i j = 0 ∨ A n i j = 1) ∧
      (∀ n i, ∃ j, A n i j = 1) ∧
      (∀ i j, (∑ w, A 0 w i * A 0 w j) = if i=j then (2:ℚ) else 0) ∧
      (∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
        (∑ v, A n i v * A n j v) + if i=j then (2:ℚ) else 0) ∧
      (∀ j : ℕ, 201^j ≤ p (7*j) ∧
        iterDiff 3 (fun n => (p n : ℚ)) (7*j+7) ≤ -(p (7*j) : ℚ)) := by
  refine ⟨fun n => size (chain seven n), mat (chain seven) (chain_next seven (by decide)),
    ?_, mat_binary _ _, mat_rows _ _, mat_first _ _ (chain_zero seven), mat_step _ _, ?_⟩
  · change size (chain seven 0) = 1
    rw [chain_zero]
    exact Fintype.card_fin 1
  intro j
  refine ⟨chain_growth seven (by decide) 201 (fun s => ?_) j, ?_⟩
  · rw [seven_size7]
    exact Nat.le_add_right _ _
  let p := fun n => size (chain seven n)
  have h : (p (7*j+7):ℚ) + 3*p (7*j+5) + p (7*j) ≤ 3*p (7*j+6) + p (7*j+4) := by
    have ht : p (7*j+7) + 3*p (7*j+5) + p (7*j) ≤ 3*p (7*j+6) + p (7*j+4) := by
      unfold p
      rw [chain_at seven (by decide) j 7 (by decide),
          chain_at seven (by decide) j 6 (by decide),
          chain_at seven (by decide) j 5 (by decide),
          chain_at seven (by decide) j 4 (by decide),
          chain_ends seven (by decide), seven_size7, seven_size6, seven_size5, seven_size4]
      have hle := prev_le j
      omega
    exact_mod_cast ht
  let f := fun n => (p n : ℚ)
  change ((f (7*j+7) - f (7*j+6)) - (f (7*j+6) - f (7*j+5))) -
    ((f (7*j+6) - f (7*j+5)) - (f (7*j+5) - f (7*j+4))) ≤ -f (7*j)
  unfold f
  linarith only [h]

end Differential
