import CritReviewExamples
import TowerRestricted

namespace Critical.Review
open Virtual Examples
open scoped Classical

/-- The domain issue and the proposed formula give genuinely different errors on the same input. -/
theorem S4_three_orders :
    Nat.card (K (Standard.V Unit example4)) = 720 ∧
    Nat.card (reportedGroup 5 12 1 ![5,0]) = 8640 ∧
    Nat.card (restrictedK (Standard.V Unit example4)) = 17280 := by
  have h : Nat.card (K (Standard.V Unit example4)) = 720 := by
    rw [Nat.card_congr S4_group.some.toEquiv,Nat.card_prod,Nat.card_zmod,Nat.card_zmod]
  refine ⟨h,?_,?_⟩
  · rw [S4_discrepancy.1,h]
  · rw [restricted_card _ ((Standard.tower Unit).V_top example4),h,Standard.order]
    decide

theorem positive_leading_gcd {c : ℕ → ℕ} {k d : ℕ} (hk : 1 ≤ k) (hc : c k = 1)
    (hd : 1 < d) : ¬ ∀ i, 1 ≤ i → i ≤ k → d ∣ c i := by
  intro h
  have h' := h k hk le_rfl
  rw [hc,Nat.dvd_one] at h'
  omega

end Critical.Review
