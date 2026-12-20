import CriticalGroups
import TorsionRealization
import RankDifferences

open scoped Classical
open Matrix Differential TorsionRealization

-- Read both zero classifications directly on arbitrary orders.
example {r : ℕ} (hr : r = 9 ∨ r = 11) {p : ℕ → ℕ} {X : Type} [PartialOrder X]
    (o : Ordinary r p X) :
    Subsingleton (TorCok (upZ o 2)) ∧ Subsingleton (TorCok (upZ o 2 * (upZ o 2)ᵀ)) := by
  have h := (small_groups_iff (r := r) (T := TorCok (upZ o 2))
    (G := TorCok (upZ o 2 * (upZ o 2)ᵀ)) (by omega) (by omega)).mp
      ⟨p,X,inferInstance,o,⟨AddEquiv.refl _⟩,⟨AddEquiv.refl _⟩⟩
  rcases h with h|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact h
  all_goals omega

-- A list indexed by Fin k, with the bound kept explicitly.
example {k : ℕ} {A : Fin k → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (A i)] (Y : ∀ i, Marked (A i)) :
    ∃ L B : ℕ, 0 < L ∧ ∀ r : ℕ, B ≤ r → L ∣ r →
      ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
        (pin : P) (D : Fin k → Layout S) (p : ℕ → ℕ),
        (∀ i j, OneStar pin (D i) (D j) ∧
          (D i).Cᵀ * (D i).C = (D j).Cᵀ * (D j).C) ∧
        ∀ i, Direct.direct p (D i) (Y i) := by
  obtain ⟨L,hL,h⟩ := Direct.simultaneous_direct Y
  exact ⟨L,1,hL,fun r hr => h r hr⟩

open Critical Critical.Virtual Polynomial

-- The displayed expression, faithfulness and the split full quotient all for the same V.
example (H : Type) [Group H] [Fintype H] {n : ℕ} (w : WordSum n) :
    let p := Critical.Young.ranks (Nat.card (ConjClasses H))
    let r := Fintype.card H
    let A : ℤ := (r:ℤ)*n
    let h := w.poly r - C ((w.poly r).eval A)
    let V := Critical.Standard.V H w
    (∃ (d : ℕ) (ρ : Wreath H n →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      (d : ℤ) = (w.poly r).eval A ∧ Function.Injective ρ ∧
      ∀ g, character V g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)) ∧
    dimension V = (w.poly r).eval A ∧
    Nonempty (K V ≃ₗ[ℤ] (Critical.Block (Critical.Paper.paperP p r n 1 /ₘ (X-C A)) (h /ₘ (X-C A)) ×
      (∀ i : Fin (Critical.maxGap p n - 1), Critical.Block (Critical.Paper.paperP p r n (i.val+2)) h))) ∧
    Nonempty (Critical.Coker (laplacian V) ≃ₗ[ℤ] ℤ × K V) := by
  exact ⟨Critical.Standard.faithful H w, Critical.Standard.dimension_eq H w,
    Critical.Paper.eq1 H w, Critical.Standard.full_cokernel H w⟩
