import CritReading
import TowerCounts

/-!
# Numerical evaluation of the presentations

All numeric reductions use integer products over finite sets, after
applying the polynomial evaluation lemmas. The group computations are
integral equivalences, including each gcd/lcm replacement.
-/

namespace Critical.Examples
open Polynomial Finset LinearEquiv
noncomputable section

variable {p q : ℕ → ℕ} {r n a b : ℕ}

/-- The block formula only sees ranks up to and including `n`. -/
theorem prefix_equiv (h : ∀ i ≤ n, p i = q i) (r : ℕ) (F : ℤ[X]) :
    Nonempty (criticalBlocks p r n F ≃ₗ[ℤ] criticalBlocks q r n F) := by
  have hg : ∀ i ∈ range (n+1), gap p i = gap q i := by
    intro i hi
    rw [mem_range] at hi
    cases i with
    | zero => exact h 0 (by omega)
    | succ i => simp only [gap_at_succ, h (i+1) (by omega), h i (by omega)]
  have hl (a : ℕ) : levels p n a = levels q n a :=
    filter_congr fun i hi => by rw [hg i hi]
  have hm : maxGap p n = maxGap q n := sup_congr rfl hg
  unfold criticalBlocks shortPoly levelPoly
  rw [hm, funext hl]
  exact ⟨LinearEquiv.refl _ _⟩

def small (i : ℕ) := [1,1,2,3,5,7,11,15].getD i 0

def eleven (i : ℕ) := [1,11,77].getD i 0

theorem small_eq (hn : n ≤ 7) (F : ℤ[X]) :
    Nonempty (criticalBlocks (Young.ranks 1) 1 n F ≃ₗ[ℤ] criticalBlocks small 1 n F) :=
  prefix_equiv (fun i hi => Young.ranks_small i (hi.trans hn)) _ _

theorem eleven_eq (F : ℤ[X]) :
    Nonempty (criticalBlocks (Young.ranks 11) 32 2 F ≃ₗ[ℤ] criticalBlocks eleven 32 2 F) := by
  apply prefix_equiv
  intro i hi
  interval_cases i
  · exact Young.ranks_zero _
  · exact Young.ranks_one _
  · exact Young.ranks_eleven_two

theorem split_tail (E : Fin n → Type) [∀ i, AddCommGroup (E i)]
    (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (hn : n = a+b)
    (ha : ∀ i, i.val < a → Nonempty (E i ≃ₗ[ℤ] A))
    (hb : ∀ i, a ≤ i.val → Nonempty (E i ≃ₗ[ℤ] B)) :
    Nonempty ((∀ i, E i) ≃ₗ[ℤ] (Fin a → A) × (Fin b → B)) := by
  subst n
  exact ⟨(splitFin (a := a) (b := b) E).trans (LinearEquiv.prodCongr
    (LinearEquiv.piCongrRight fun i => (ha _ i.isLt).some)
    (LinearEquiv.piCongrRight fun j => (hb _ (Nat.le_add_right a j.val)).some))⟩

theorem gcd_step (s t : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j)
    (hg : 0 < Nat.gcd (s i) (s j)) (ht : ∀ k, pairStep s i j k = t k) :
    Nonempty (Invariants s ≃ₗ[ℤ] Invariants t) := by
  have h := Diagonal.diagonalMap s
  have h' := h.pair hij hg
  rw [funext ht] at h'
  exact ⟨h.quotient.some.symm.trans h'.quotient.some⟩

theorem pair_gcd (a b c d : ℕ) (hp : 0 < Nat.gcd a b)
    (hc : Nat.gcd a b = c) (hd : Nat.lcm a b = d) :
    Nonempty ((ZMod a × ZMod b) ≃ₗ[ℤ] ZMod c × ZMod d) := by
  let s := ![a,b]
  let t := ![c,d]
  obtain ⟨e⟩ := gcd_step s t 0 1 (by decide) hp (by
    rw [Fin.forall_fin_two]
    exact ⟨hc, hd⟩)
  exact ⟨(piFinTwo ℤ fun i => ZMod (s i)).symm.trans
    (e.trans (piFinTwo ℤ fun i => ZMod (t i)))⟩

def evalLevels (r n : ℕ) (l : Finset ℕ) (z : ℤ) : ℤ :=
  ∏ i ∈ l, (z - rootAt r n i)

def entry₁ (r n : ℕ) (l : Finset ℕ) : ℕ :=
  let z := (r : ℤ)*n
  let u := evalLevels r n l z
  let v := evalLevels r n l (-z)
  Nat.gcd u.natAbs (Nat.gcd ((u-v)/(z-(-z))).natAbs v.natAbs)

def entry₂ (r n : ℕ) (l : Finset ℕ) : ℕ :=
  let z := (r : ℤ)*n
  (evalLevels r n l z * evalLevels r n l (-z)).natAbs / entry₁ r n l

abbrev pairGroup (r n : ℕ) (l : Finset ℕ) :=
  ZMod (entry₁ r n l) × ZMod (entry₂ r n l)

theorem square (hp : p 0 = 1) (hr : 0 < r) (hn : 0 < n) :
    Nonempty (criticalBlocks p r n (X^2) ≃ₗ[ℤ]
      ZMod (evalLevels r n ((levels p n 0).erase 0) (-((r:ℤ)*n))).natAbs ×
      (∀ i : Fin (maxGap p n - 1), pairGroup r n (levels p n (i.val+1)))) := by
  have hz : 0 < (r : ℤ)*n := by positivity
  have h := quadratic_critical hp (centered_square r n) (by omega) hr
  have he (l : Finset ℕ) (z : ℤ) :
      (∏ i ∈ l, (X-C (rootAt r n i))).eval z = evalLevels r n l z := by
    rw [Polynomial.eval_prod]
    simp [evalLevels]
  refine ⟨h.some.trans (LinearEquiv.prodCongr ?_ (LinearEquiv.piCongrRight fun i => ?_))⟩
  · unfold shortPoly
    rw [he]
  · unfold quadraticSecond quadraticGcd slope levelPoly
    rw [he, he]
    exact LinearEquiv.refl _ _

theorem pair_eq {l : Finset ℕ} (h₁ : entry₁ r n l = a) (h₂ : entry₂ r n l = b) :
    Nonempty (pairGroup r n l ≃ₗ[ℤ] ZMod a × ZMod b) := by
  subst a
  subst b
  exact ⟨LinearEquiv.refl _ _⟩

theorem pair_unit {l : Finset ℕ} (h₁ : entry₁ r n l = 1) (h₂ : entry₂ r n l = b) :
    Nonempty (pairGroup r n l ≃ₗ[ℤ] ZMod b) :=
  ⟨(pair_eq h₁ h₂).some.trans uniqueProd⟩

end
end Critical.Examples
