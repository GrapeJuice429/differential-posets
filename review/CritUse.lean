import CriticalGroups
open Critical Critical.Virtual Module Polynomial Finset
noncomputable section
namespace VerifyCritical
abbrev R := Localization.AtPrime OnePrime.three
local notation "V" => OnePrime.V R
local notation "U" => OnePrime.U R
local notation "D" => OnePrime.D R

theorem localized_counterexample :
  let p (i : ℕ) := finrank R (V i)
  (∀ i, Free R (V i) ∧ Module.Finite R (V i)) ∧
  (∀ i, ∃ T : V (i+1) →ₗ[R] V i, T.comp (U i) = LinearMap.id) ∧
  (∀ i, Function.Surjective (D i) ∧ Function.Injective ((D i).comp (U i))) ∧
  (D 0).comp (U 0) = (2 : R) • LinearMap.id ∧
  (∀ i, (D (i+1)).comp (U (i+1)) - (U i).comp (D i) = (2:R) • LinearMap.id) ∧
  p 0 = 1 ∧ p 1 = 1 ∧ p 2 = 2 ∧ p 3 = 4 ∧ ¬ gap p 0 ≤ gap p 1 := by
  obtain ⟨z,o,lt,f,sp,on,inj,b,s⟩ := OnePrime.at_three
  refine ⟨f,sp,fun i => ⟨on i,inj i⟩,b,fun i => ?_,z,o,?_,?_,not_le.mpr lt⟩
  · rw [s, add_sub_cancel_left]
  · change finrank R ((Unit ⊕ Unit) → R) = 2
    simp
  · change finrank R (((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) → R) = 4
    simp

theorem integral_positive {M : ℕ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Free ℤ (M i)]
    [∀ i, Module.Finite ℤ (M i)] (S : System M 2) (h : ranks M 0 = 1) : 2 ≤ ranks M 1 := by
  have H := S.gap_distance (m:=1) (j:=1) h (by decide) (by decide) (by decide)
  change ranks M 0 ≤ ranks M 1 - ranks M 0 at H
  omega

variable (H : Type) [Group H] [Fintype H] {n ℓ : ℕ} [Fact ℓ.Prime] (w : WordSum n)
theorem nullity :
   finrank (ZMod ℓ) (ModN (K (Standard.V H w)) ℓ) + 1 =
   ∑ u : ZMod ℓ,
     largest ((range (n+1)).filter (fun i => u = (((Fintype.card H:ℤ) * (↑(n-i) : ℤ) : ℤ) : ZMod ℓ)))
       (gap (Young.ranks (Nat.card (ConjClasses H))))
       (let h := w.poly (Fintype.card H)
        let bar := (h - C (h.eval ((Fintype.card H:ℤ) * n))).map (Int.castRingHom (ZMod ℓ))
        if bar = 0 then n+1 else rootMultiplicity u bar) :=
  Critical.Paper.exact_nullity H w

theorem positive_iff_divides :
   0 < finrank (ZMod ℓ) (ModN (K (Standard.V H w)) ℓ) ↔ ℓ ∣ Nat.card (K (Standard.V H w)) := by
  rw [← Standard.relevant_primes H w, ← Critical.Paper.exact_nullity H w]
  change 0 < modDim (K (Standard.V H w)) ℓ ↔ _
  omega

def repeatAtPrime (n ℓ : ℕ) [Fact ℓ.Prime] : WordSum n :=
  ⟨1,by decide,fun _ => .down (.up .done),fun _ => ℓ,fun _ => (Fact.out : ℓ.Prime).pos,
    fun _ => Nat.one_pos⟩

theorem actual_zero_case (n ℓ : ℕ) [Fact ℓ.Prime] :
    finrank (ZMod ℓ) (ModN (K (Standard.V H (repeatAtPrime n ℓ))) ℓ) + 1 =
      Young.ranks (Nat.card (ConjClasses H)) n := by
  apply Critical.Paper.zero_reduction
  rw [reducePoly_zero, centered, WordSum.poly]
  simp only [repeatAtPrime, Finset.univ_unique, Finset.sum_singleton,eval_mul, eval_C, _root_.map_mul]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

end VerifyCritical
#print axioms VerifyCritical.localized_counterexample
#print axioms VerifyCritical.integral_positive
#print axioms VerifyCritical.nullity
#print axioms VerifyCritical.positive_iff_divides
#print axioms VerifyCritical.actual_zero_case
