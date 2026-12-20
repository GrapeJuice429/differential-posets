import CritReduction
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Recovery of the integral Smith entries from the cokernel

The ratio between the cardinalities of consecutive prime-power
reductions counts precisely the factors divisible by the higher prime
power. This also handles zeros and allows comparing two chains of
different lengths from the end.
-/

noncomputable section
namespace Critical
open Module Finset

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {m n p : ℕ}
  {s : Fin n → ℕ} {t : Fin m → ℕ}

/-- The product of cyclic groups for a list of invariant factors.
A factor of order zero denotes an infinite cyclic group. -/
abbrev Invariants {n : ℕ} (s : Fin n → ℕ) := ∀ i, ZMod (s i)

theorem card_reduction (s : Fin n → ℕ) (d : ℕ) :
    Nat.card (ModN (Invariants s) d) = ∏ i, Nat.gcd d (s i) := by
  rw [Nat.card_congr (modPi (fun i => ZMod (s i)) d).toEquiv,Nat.card_pi]
  apply prod_congr rfl
  intro i _
  rw [Nat.card_congr (mod_zmod _ _).some.toEquiv,Nat.card_zmod]

theorem gcd_prime_step (hp : p.Prime) (k x : ℕ) :
    Nat.gcd (p^(k+1)) x = Nat.gcd (p^k) x * (if p^(k+1) ∣ x then p else 1) := by
  split
  · rename_i h
    rw [Nat.gcd_eq_left h,Nat.gcd_eq_left (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) h),pow_succ]
  · rename_i h
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^(k+1)) x)
    have hie : i ≠ k+1 := fun hu => h (Nat.gcd_eq_left_iff_dvd.mp (by rw [he,hu]))
    rw [mul_one]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (by rw [he]; exact pow_dvd_pow _ (by omega)) (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (pow_dvd_pow _ (Nat.le_succ _)))
        (Nat.gcd_dvd_right _ _)

theorem card_reduction_step (s : Fin n → ℕ) (hp : p.Prime) (k : ℕ) :
    Nat.card (ModN (Invariants s) (p^(k+1))) =
      Nat.card (ModN (Invariants s) (p^k)) * p^divisibleCount s (p^(k+1)) := by
  rw [card_reduction,card_reduction]
  simp_rw [gcd_prime_step hp k]
  rw [prod_mul_distrib,← prod_filter,prod_const]
  rfl

theorem divisibleCount_equiv (e : Invariants s ≃ₗ[ℤ] Invariants t) (hp : p.Prime) (k : ℕ) :
    divisibleCount s (p^(k+1)) = divisibleCount t (p^(k+1)) := by
  have he := card_reduction_step s hp k
  rw [Nat.card_congr (modEquiv e _).toEquiv,Nat.card_congr (modEquiv e _).toEquiv,
    card_reduction_step t hp k] at he
  have hpos : 0 < Nat.card (ModN (Invariants t) (p^k)) := by
    rw [card_reduction]
    exact prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (Nat.pow_pos hp.pos)
  exact (Nat.pow_right_inj hp.one_lt).mp (Nat.mul_left_cancel hpos he.symm)

theorem nonunits_equiv (hs : DivChain s) (ht : DivChain t)
    (e : Invariants s ≃ₗ[ℤ] Invariants t) : n - unitCount s = m - unitCount t := by
  have h : ∀ p : ℕ, p.Prime → divisibleCount s p = divisibleCount t p :=
    fun p hp => by simpa using divisibleCount_equiv e hp 0
  apply le_antisymm
  · obtain ⟨p,hp,hc⟩ := hs.max_count
    rw [←hc,h p hp]
    exact divisibleCount_le _ hp
  · obtain ⟨p,hp,hc⟩ := ht.max_count
    rw [←hc,← h p hp]
    exact divisibleCount_le _ hp

theorem terminal_iff (P : Fin n → Prop) [DecidablePred P]
    (h : ∀ i j, i ≤ j → P i → P j) (i : Fin n) :
    P i ↔ n - i.val ≤ (univ.filter P).card := by
  constructor
  · intro hi
    rw [← Fin.card_Ici]
    exact card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _,h i j (mem_Ici.mp hj) hi⟩)
  · intro hc
    by_contra hi
    have hs : univ.filter P ⊆ Ioi i := fun j hj =>
      mem_Ioi.mpr (lt_of_not_ge (fun hji => hi (h j i hji (mem_filter.mp hj).2)))
    have hh := hc.trans (card_le_card hs)
    rw [Fin.card_Ioi] at hh
    omega

theorem DivChain.dvd_iff (h : DivChain s) (d : ℕ) (i : Fin n) :
    d ∣ s i ↔ n - i.val ≤ divisibleCount s d :=
  terminal_iff (fun j => d ∣ s j) (fun _ _ hij hd => dvd_trans hd (h _ _ hij)) i

theorem DivChain.unit_iff (h : DivChain s) (i : Fin n) : s i = 1 ↔ i.val < unitCount s := by
  have he := terminal_iff (fun j => s j ≠ 1)
    (fun j k hjk hj hk => hj (Nat.dvd_one.mp (hk ▸ h j k hjk))) i
  have := unitCount_add s
  omega

theorem DivChain.entries_eq (hs : DivChain s) (ht : DivChain t)
    (e : Invariants s ≃ₗ[ℤ] Invariants t) (i : Fin n) (j : Fin m)
    (hij : n - i.val = m - j.val) : s i = t j := by
  have h : ∀ p k : ℕ, p.Prime → (p^k ∣ s i ↔ p^k ∣ t j) := by
    intro p k hp
    cases k with
    | zero => simp
    | succ k => rw [hs.dvd_iff,ht.dvd_iff,hij,divisibleCount_equiv e hp k]
  exact Nat.dvd_antisymm
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr (fun p k hp => (h p k hp).mp))
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr (fun p k hp => (h p k hp).mpr))

theorem DivChain.unique {t : Fin n → ℕ} (hs : DivChain s) (ht : DivChain t)
    (e : Invariants s ≃ₗ[ℤ] Invariants t) : s = t :=
  funext fun i => hs.entries_eq ht e i i rfl

theorem Smith.unique {T : Module.End ℤ A} {U : Module.End ℤ B} {t : Fin n → ℕ}
    (hs : Smith T s) (ht : Smith U t) (he : Nonempty (Coker T ≃ₗ[ℤ] Coker U)) :
    s = t :=
  hs.chain.unique ht.chain (hs.cokernel.some.symm.trans (he.some.trans ht.cokernel.some))

end Critical
