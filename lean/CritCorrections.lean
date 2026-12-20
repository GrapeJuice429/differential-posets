import CritTower

/-!
# Detecting the relevant primes and the discrepancy in the induced formula

The nullity exceeds one exactly at the primes dividing the order of the
critical group. In the induced case the uncorrected multiplicity would
append one cyclic factor of order `d` in precisely the exceptional cases.
-/

namespace Critical
open Gaetz Virtual
open scoped Classical
noncomputable section

theorem modDim_pos_iff {G : Type} [AddCommGroup G] [Finite G] {ℓ : ℕ} (hp : ℓ.Prime) :
    0 < modDim G ℓ ↔ ℓ ∣ Nat.card G := by
  letI : Module.Finite ℤ G := Module.Finite.of_finite
  letI : Fact ℓ.Prime := ⟨hp⟩
  constructor
  · intro h
    have hd : Nat.card (ModN G ℓ) ∣ Nat.card G :=
      (multiples G ℓ).toAddSubgroup.card_quotient_dvd_card
    rw [mod_card G hp] at hd
    exact dvd_trans (dvd_pow_self ℓ h.ne') hd
  · intro hd
    by_contra! hz
    have hh : Nat.card (ModN G ℓ) = 1 := by rw [mod_card G hp,Nat.eq_zero_of_le_zero hz,pow_zero]
    letI := (Nat.card_eq_one_iff_unique.mp hh).1
    have hi : Function.Injective (fun x : G => ℓ • x) := by
      apply Finite.injective_iff_surjective.mpr
      intro y
      obtain ⟨x,hx⟩ := (reduction_eq_zero y (p := ℓ)).mp (Subsingleton.elim _ _)
      exact ⟨x, by simpa using hx⟩
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' ℓ hd
    have he : x = 0 := hi (by change ℓ • x = ℓ • (0:G); rw [smul_zero,← hx,addOrderOf_nsmul_eq_zero])
    rw [he,addOrderOf_zero] at hx
    exact hp.ne_one hx.symm

/-- The product suggested by the uncorrected unit count `u`. -/
abbrev reportedGroup (P d u : ℕ) {m : ℕ} (t : Fin m → ℕ) :=
  (Fin (P+u-2*m) → ZMod d) × Invariants (fun i => d * finiteFactors t i)

theorem correction {p : ℕ → ℕ} {n k r d b : ℕ} {s : Fin b → ℕ}
    (hp : p 0 = 1)
    (hu : unitCount s = below p n (2*k) - epsilon r n k)
    (hb : 2*b ≤ p n + unitCount s) :
    Nonempty (reportedGroup (p n) d (below p n (2*k)) s ≃ₗ[ℤ]
      (Fin (epsilon r n k) → ZMod d) × inducedGroup (p n) d s) := by
  have hle : epsilon r n k ≤ below p n (2*k) := by
    unfold epsilon
    split
    · rename_i h
      rw [h.2.1,below,if_pos le_rfl,Nat.sub_self,hp]
    · exact Nat.zero_le _
  have h : p n + below p n (2*k) - 2*b =
      epsilon r n k + (p n + unitCount s - 2*b) := by omega
  unfold reportedGroup
  rw [h]
  exact ⟨((splitFin (a := epsilon r n k) (b := p n + unitCount s - 2*b)
    fun _ => ZMod d).prodCongr (LinearEquiv.refl _ _)).trans (LinearEquiv.prodAssoc _ _ _ _)⟩

namespace Standard

variable (H : Type) [Group H] [Fintype H] {n k b ℓ : ℕ} {s : Fin b → ℕ}

theorem relevant_primes (w : WordSum n) [Fact ℓ.Prime] :
    1 < residueSum (Young.ranks (Nat.card (ConjClasses H))) (Fintype.card H)
      n (centered (Fintype.card H) n (w.poly (Fintype.card H))) ℓ ↔
      ℓ ∣ Nat.card (K (V H w)) := by
  letI : Finite (K (V H w)) := (tower H).critical_finite w
  rw [← modDim_pos_iff (Fact.out : ℓ.Prime), modular_dimension]
  omega

theorem reported_group (hk : 0 < k) (hn : k ≤ n) (hd : 1 < inducedIndex (Fintype.card H) n k)
    (ht : Smith ((tower H).system.lowerMatrix n k) s) :
    Nonempty (reportedGroup (Young.ranks (Nat.card (ConjClasses H)) n)
        (inducedIndex (Fintype.card H) n k)
        (below (Young.ranks (Nat.card (ConjClasses H))) n (2*k)) s ≃ₗ[ℤ]
      (Fin (epsilon (Fintype.card H) n k) → ZMod (inducedIndex (Fintype.card H) n k)) ×
      K (V H (fallingSum hk hn))) := by
  obtain ⟨_,_,hu,hb,he⟩ := induced_permutation H hk hn hd ht
  exact ⟨(correction (d := inducedIndex _ _ _) (Young.ranks_zero _) hu hb).some.trans
    ((LinearEquiv.refl _ _).prodCongr he.some.symm)⟩

theorem reported_discrepancy (hk : 0 < k) (hn : k ≤ n)
    (hd : 1 < inducedIndex (Fintype.card H) n k)
    (ht : Smith ((tower H).system.lowerMatrix n k) s) :
    let d := inducedIndex (Fintype.card H) n k
    let p := Young.ranks (Nat.card (ConjClasses H))
    let B := reportedGroup (p n) d (below p n (2*k)) s
    let G := K (V H (fallingSum hk hn))
    Nat.card B = d ^ epsilon (Fintype.card H) n k * Nat.card G ∧
      (Nat.card B ≠ Nat.card G ↔
        Fintype.card H = 1 ∧ n = 2*k ∧ (Odd k ∨ k = 2)) := by
  dsimp only
  letI : Finite (K (V H (fallingSum hk hn))) := (tower H).critical_finite _
  rw [Nat.card_congr (reported_group H hk hn hd ht).some.toEquiv,
    Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  refine ⟨rfl,?_⟩
  unfold epsilon
  split
  · rename_i h
    rw [pow_one]
    have hlt := Nat.mul_lt_mul_of_pos_right hd (Nat.card_pos (α := K (V H (fallingSum hk hn))))
    rw [one_mul] at hlt
    exact iff_of_true hlt.ne' h
  · rename_i h
    simp [h]

end Standard
end
end Critical
