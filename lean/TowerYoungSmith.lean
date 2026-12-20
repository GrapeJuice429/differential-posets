import TowerGapGrowth
import TowerShortLift
import TowerStrings

/-! # Integral polynomial Smith forms for systems with Young-product ranks -/

noncomputable section
namespace Critical
open Module Polynomial Finset
open scoped Classical

namespace Young
variable {c r n : ℕ}

theorem maxGap_zero (c : ℕ) : maxGap (ranks c) 0 = 1 := by
  simp [maxGap]

theorem maxGap_one_one : maxGap (ranks 1) 1 = 1 := by
  refine le_antisymm (maxGap_le ?_) (maxGap_pos (ranks_zero _) _)
  intro i hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl <;> simp

theorem maxGap_le_succ (hc : 0 < c) (hp : 0 < gap (ranks c) (n+1)) :
    maxGap (ranks c) n ≤ gap (ranks c) (n+1) := by
  apply maxGap_le
  intro i hi
  by_cases h : i = 0
  · simpa [h] using hp
  exact gaps_mono_positive hc (by omega) (Nat.le_succ_of_le hi)

theorem one_plateau (he : maxGap (ranks 1) n = gap (ranks 1) (n+1)) :
    SmallConstant ((levelPoly (ranks 1) 1 n (gap (ranks 1) (n+1) - 1)).eval (-1)) := by
  rcases n with _|_|_|n
  · simp [maxGap_zero] at he
  · rw [← he,maxGap_one_one]
    norm_num [SmallConstant,levelPoly_succ,levelPoly_zero]
  · have hm : maxGap (ranks 1) 2 = 1 := (maxGap_eq (by decide) (by simp)).trans gap_one_two
    rw [← he,hm]
    norm_num [SmallConstant,levelPoly_succ,levelPoly_zero]
  have hg : maxGap (ranks 1) (n+2) < gap (ranks 1) (n+4) := by
    rw [maxGap_eq (by decide) ((gap_pos_iff (by decide) _).mpr (Or.inr (by omega)))]
    exact gaps_two_steps (by omega)
  have hu : maxGap (ranks 1) (n+2) ≤ gap (ranks 1) (n+4) - 1 := by omega
  rw [levelPoly_succ,levelPoly_trivial _ hu,one_comp,one_mul]
  split <;> simp [SmallConstant]

/-- A plateau in a one- or two-color unweighted system only uses small units. -/
theorem small_plateau (hc : 0 < c) (h₁ : c = 1 → r = 1) (h₂ : c = 2 → r = 2)
    (he : maxGap (ranks c) n = gap (ranks c) (n+1)) :
    SmallConstant ((levelPoly (ranks c) r n (gap (ranks c) (n+1)-1)).eval (-(r:ℤ))) := by
  by_cases h : c = 1
  · subst c
    rw [h₁ rfl,Nat.cast_one]
    exact one_plateau he
  have hc' : 2 ≤ c := by omega
  by_cases hn : n = 0
  · subst n
    rw [maxGap_zero,gap_one] at he
    have h : c = 2 := by omega
    subst c
    rw [h₂ rfl]
    norm_num [SmallConstant,levelPoly_zero]
  have hm := maxGap_eq hc ((gap_pos_iff hc n).mpr (Or.inl h))
  exact ((gaps_strict_two hc' (Nat.pos_of_ne_zero hn)).ne (hm.symm.trans he)).elim

end Young

namespace System
variable {A : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module.Free ℤ (A n)]
  [∀ n, Module.Finite ℤ (A n)] {r c : ℕ} (S : System A r)

/-- No assertion about a polynomial Smith form is assumed in this theorem. -/
theorem integral_young (hr : ranks A = Young.ranks c) (hc : 0 < c)
    (h₁ : c = 1 → r = 1) (h₂ : c = 2 → r = 2) (n : ℕ) : S.IntegralLevel n := by
  induction n with
  | zero => exact S.cyclic_integral (by rw [hr,Young.ranks_zero]) 0 (by simp)
  | succ n ih =>
    by_cases hz : gap (ranks A) (n+1) = 0
    · exact S.integral_no_gap ih hz
    have hp := Nat.pos_of_ne_zero hz
    have hm : maxGap (ranks A) n ≤ gap (ranks A) (n+1) := by
      rw [hr] at hp ⊢
      exact Young.maxGap_le_succ hc hp
    rcases hm.eq_or_lt with h|h
    · apply S.integral_step_small ih h.le hp
      rw [hr] at h ⊢
      exact Young.small_plateau hc h₁ h₂ h
    exact S.cyclic_integral_step ih h

theorem polynomial_smith_young (hr : ranks A = Young.ranks c) (hc : 0 < c)
    (h₁ : c = 1 → r = 1) (h₂ : c = 2 → r = 2) (n : ℕ) :
    PolynomialSmith (S.W n) := by
  obtain ⟨v,H⟩ := S.integral_young hr hc h₁ h₂ n
  apply H.polynomial_smith
  intro i j
  rcases le_total i.val j.val with h|h
  · exact Or.inr (levelPoly_dvd _ _ _ h)
  exact Or.inl (levelPoly_dvd _ _ _ h)

end System
end Critical
