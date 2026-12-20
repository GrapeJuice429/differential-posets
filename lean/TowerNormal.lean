import TowerFalling

/-!
# Normal ordering in the falling-power basis

Appending a down step either increases the falling index or contributes a
contraction. The support bound rules out negative contraction coefficients,
including for paths starting with downward steps.
-/

noncomputable section
namespace Critical
open Polynomial

def shiftCoeff (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => c i

def nextCoeff (r m n : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  shiftCoeff c i + r * (m+1+i-n) * c i

variable {r m n k : ℕ} {c : ℕ → ℕ}

theorem falling_times_linear (r m n i b : ℕ) (hb : b ≠ 0 → n ≤ m+1+i) :
    C (b : ℤ) * falling r i * (X + C ((r : ℤ) * ((m : ℤ)+1-n))) =
      C (b : ℤ) * falling r (i+1) +
      C (↑(r * (m+1+i-n) * b) : ℤ) * falling r i := by
  by_cases h : b = 0
  · simp [h]
  have he : (↑(r * (m+1+i-n) * b) : ℤ) =
      ((r : ℤ) * i + (r : ℤ) * ((m : ℤ) + 1 - n)) * b := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (hb h)]
    push_cast
    ring
  rw [falling_succ, he]
  simp only [_root_.map_mul, _root_.map_add]
  ring

theorem normal_step (r m n k : ℕ) (c : ℕ → ℕ) (hs : ∀ i, c i ≠ 0 → n ≤ m+1+i ∧ i ≤ k) :
    (∑ i ∈ Finset.range (k+1), C (c i : ℤ) * falling r i) *
      (X + C ((r : ℤ) * ((m : ℤ)+1-n))) =
    ∑ i ∈ Finset.range (k+2), C (nextCoeff r m n c i : ℤ) * falling r i := by
  have hz : c (k+1) = 0 := by
    by_contra h
    exact (Nat.not_succ_le_self _) (hs _ h).2
  rw [Finset.sum_mul]
  simp_rw [fun i => falling_times_linear r m n i (c i) (fun h => (hs _ h).1)]
  simp only [nextCoeff, Nat.cast_add, _root_.map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ' (fun i => C (shiftCoeff c i : ℤ) * falling r i)]
    simp [shiftCoeff]
  · rw [Finset.sum_range_succ (fun i => C (↑(r * (m+1+i-n) * c i) : ℤ) * falling r i) (k+1)]
    simp [hz]

theorem nextCoeff_support (r m n k : ℕ) (c : ℕ → ℕ)
    (hs : ∀ i, c i ≠ 0 → n ≤ m+1+i ∧ i ≤ k) :
    ∀ i, nextCoeff r m n c i ≠ 0 → n ≤ m+i ∧ i ≤ k+1 := by
  intro i hi
  by_cases h : shiftCoeff c i = 0
  · have h₁ : m+1+i-n ≠ 0 := fun he => hi (by simp [nextCoeff,h,he])
    have h₂ : c i ≠ 0 := fun he => hi (by simp [nextCoeff,h,he])
    have := (hs i h₂).2
    omega
  · cases i with
    | zero => exact (h rfl).elim
    | succ i =>
      have := hs i h
      omega

namespace Walk

/-- The falling expansion has nonnegative integral coefficients, leading
coefficient one, and no index below the net number of steps down. -/
theorem normal_supported (p : Walk n m) (r : ℕ) :
    ∃ c : ℕ → ℕ, c p.downs = 1 ∧ (∀ i, c i ≠ 0 → n ≤ m+i ∧ i ≤ p.downs) ∧
      p.poly r = ∑ i ∈ Finset.range (p.downs+1), C (c i : ℤ) * falling r i := by
  induction p with
  | done =>
    refine ⟨fun i => if i = 0 then 1 else 0, by simp [downs], ?_, by simp [poly, downs]⟩
    intro i h
    simp at h
    simp [h,downs]
  | @up m p ih =>
    obtain ⟨c,hc,hs,he⟩ := ih
    exact ⟨c,hc,fun i hi => by have := hs i hi; rw [downs]; omega,he⟩
  | @down m p ih =>
    obtain ⟨c,hc,hs,he⟩ := ih
    have hz : c (p.downs+1) = 0 := by
      by_contra h
      exact (Nat.not_succ_le_self _) (hs _ h).2
    refine ⟨nextCoeff r m n c, by simp [downs,nextCoeff,shiftCoeff,hz,hc],
      nextCoeff_support r m n _ c hs, ?_⟩
    rw [poly, he, normal_step r m n _ c hs, downs]

theorem normal (p : Walk n m) (r : ℕ) :
    ∃ c : ℕ → ℕ, c p.downs = 1 ∧
      p.poly r = ∑ i ∈ Finset.range (p.downs+1), C (c i : ℤ) * falling r i := by
  obtain ⟨c,hc,_,he⟩ := p.normal_supported r
  exact ⟨c,hc,he⟩

end Walk
end Critical
