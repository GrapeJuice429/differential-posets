import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Split integral up/down systems

The index of either map is the lower rank of its edge. No preferred bases or
transpose hypothesis are needed for the integral cokernel calculation.
-/

noncomputable section

namespace Critical

/-- A system with split up maps, surjective down maps and differential parameter `r`. -/
structure System (M : ℕ → Type) [∀ n, AddCommGroup (M n)] (r : ℕ) where
  U : ∀ i, M i →ₗ[ℤ] M (i+1)
  D : ∀ i, M (i+1) →ₗ[ℤ] M i
  split : ∀ i, ∃ L : M (i+1) →ₗ[ℤ] M i, L.comp (U i) = LinearMap.id
  onto : ∀ i, Function.Surjective (D i)
  start : (D 0).comp (U 0) = (r : ℤ) • LinearMap.id
  step : ∀ i, (D (i+1)).comp (U (i+1)) = (U i).comp (D i) + (r : ℤ) • LinearMap.id

/-- Rank gap, with zero below rank zero. -/
def gap (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0
  | n+1 => p (n+1) - p n

-- Produce the common equations before using them on separate branches.
theorem gap_at_zero (p : ℕ → ℕ) : gap p 0 = p 0 := by simp [gap]

theorem gap_at_succ (p : ℕ → ℕ) (n : ℕ) : gap p (n+1) = p (n+1) - p n := by simp [gap]

/-- Integer ranks of the modules. -/
def ranks (M : ℕ → Type) [∀ n, AddCommGroup (M n)] (i : ℕ) : ℕ :=
  Module.finrank ℤ (M i)

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] {r : ℕ} (S : System M r)

/-- Up after down, with the zero endomorphism on the bottom rank. -/
def W : ∀ i, Module.End ℤ (M i)
  | 0 => 0
  | i+1 => (S.U i).comp (S.D i)

@[simp] theorem W_zero : S.W 0 = 0 := rfl

theorem W_succ (i : ℕ) : S.W (i+1) = (S.U i).comp (S.D i) := rfl

theorem DU (i : ℕ) : (S.D i).comp (S.U i) = S.W i + (r : ℤ) • LinearMap.id := by
  cases i with
  | zero => simpa only [W_zero, zero_add] using S.start
  | succ i => exact S.step i

theorem up_injective (i : ℕ) : Function.Injective (S.U i) := by
  obtain ⟨L, hL⟩ := S.split i
  apply Function.LeftInverse.injective (g := L)
  intro x
  exact LinearMap.congr_fun hL x

end System
end Critical
