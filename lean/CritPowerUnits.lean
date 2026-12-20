import CritPowers

/-!
# Unit counts for the two powers

The upper boundary is handled by the first-entry criterion. For the
lower matrix the exceptional cases are exactly the odd boundary and
the boundary of order two, both at parameter one.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {r n m k b : ℕ} {s : Fin b → ℕ}

/-- The gap conditions at parameter one used for the boundary and
interior estimates. They hold for the ordinary Young lattice. -/
structure YoungGaps (p : ℕ → ℕ) : Prop where
  one : gap p 1 = 0
  monotone : ∀ i j, 0 < i → i ≤ j → gap p i ≤ gap p j

/-- The exceptional correction to the lower unit count. -/
def epsilon (r n k : ℕ) : ℕ :=
  if r = 1 ∧ n = 2*k ∧ (Odd k ∨ k = 2) then 1 else 0

theorem falling_normal (r n : ℕ) :
    falling r n = ∑ i ∈ range (n+1), C (↑(if i = n then 1 else 0 : ℕ) : ℤ) * falling r i := by
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  · intro i _ hi
    simp [hi]

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M r)

theorem critical_one_free (h₀ : ranks M 0 = 1) {F : ℤ[X]} (h : TopValue r n F)
    (hs : Smith (criticalMatrix (S.W n) r n F) s) : OneFree s := by
  letI := criticalBlocks_finite h₀ h
  exact hs.one_free (S.full_critical h₀ n F)

theorem falling_units (h₀ : ranks M 0 = 1) (hr : 0 < r)
    (hg : r = 1 → YoungGaps (ranks M)) (hk : 0 < k) (hn : k ≤ n)
    (hd : 1 < inducedIndex r n k) (hs : Smith (criticalMatrix (S.W n) r n (falling r k)) s) :
    unitCount s = ranks M (n-k) := by
  obtain ⟨ℓ,hℓ,hdiv⟩ := Nat.exists_prime_and_dvd hd.ne'
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  have hle := S.unit_upper h₀ (reduce_centered_falling hn hdiv) hs
  rw [below,if_pos hn] at hle
  apply le_antisymm hle
  by_cases hr' : r = 1
  · subst r
    obtain ⟨h₁,hg⟩ := hg rfl
    rcases hn.eq_or_lt with he|hlt
    · subst k
      have hn' : 2 ≤ n := by
        by_contra hh
        have he : n = 1 := by omega
        simp [he,inducedIndex] at hd
      let c := fun i => if i = n then 1 else 0
      have hc : c n = 1 := if_pos rfl
      have he := S.boundary_first h₀ h₁ hn' (falling_monic 1 n) (falling_degree 1 n)
        hc (falling_normal _ _) hs
      have hgcd : boundaryGcd n c = 1 := by
        simp [boundaryGcd,c,show n-1 ≠ n by omega]
      have hne : unitCount s ≠ 0 := by
        rw [ne_eq,hs.chain.unitCount_zero (S.smith_size_pos h₀ hs),he,hgcd]
        simp
      rw [Nat.sub_self,h₀]
      omega
    · exact S.unit_bound h₀ (falling_monic _ _) (falling_degree _ _) hk hn
        (S.terminal_gaps h₀ hr (Nat.sub_pos_of_lt hlt) hg) hs
  · exact S.unit_bound h₀ (falling_monic _ _) (falling_degree _ _) hk hn
      (fun i j hi hj _ => S.gaps_monotone h₀ (by omega) (by omega : i ≤ j)) hs

/-- A common prime realizing the falling-power rank in the lower matrix
when the exponent is at least two, or in the interior at exponent one. -/
theorem rising_upper_one (S : System M 1) (h₀ : ranks M 0 = 1)
    (hk : 0 < k) (h : 1 < k ∨ 1 < m)
    (hs : Smith (criticalMatrix (S.W m) 1 m (rising 1 k)) s) :
    unitCount s ≤ below (ranks M) m k := by
  by_cases hk' : 1 < k
  · obtain ⟨ℓ,hℓ,hdiv⟩ := Nat.exists_prime_and_dvd hk'.ne'
    letI : Fact ℓ.Prime := ⟨hℓ⟩
    exact S.unit_upper h₀ (reduce_centered_rising 1 m hk hdiv) hs
  · have hm := h.resolve_left hk'
    obtain ⟨ℓ,hℓ,hdiv⟩ := Nat.exists_prime_and_dvd hm.ne'
    letI : Fact ℓ.Prime := ⟨hℓ⟩
    have he : k = 1 := by omega
    subst k
    exact S.unit_upper h₀ (reduce_rising_one hdiv) hs

theorem rising_boundary (S : System M 1) (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0)
    (hk : 2 ≤ k) (hs : Smith (criticalMatrix (S.W k) 1 k (rising 1 k)) s) :
    unitCount s = 1 - epsilon 1 (k+k) k := by
  have hle := S.rising_upper_one h₀ (by omega) (Or.inl hk) hs
  rw [below,if_pos (le_refl _),Nat.sub_self,h₀] at hle
  have he := S.boundary_first h₀ h₁ hk (rising_monic 1 k) (rising_degree 1 k)
    (risingCoeff_self k) (rising_eq_sum k) hs
  have hz := hs.chain.unitCount_zero (S.smith_size_pos h₀ hs)
  rw [he,ne_eq,rising_boundaryGcd_eq_one_iff k hk,← Nat.not_odd_iff_even] at hz
  rw [epsilon]
  split <;> grind

theorem rising_units_one (S : System M 1) (h₀ : ranks M 0 = 1) (hg : YoungGaps (ranks M))
    (hk : 0 < k) (hs : Smith (criticalMatrix (S.W m) 1 m (rising 1 k)) s) :
    unitCount s = below (ranks M) m k - epsilon 1 (m+k) k := by
  have hz := (S.critical_one_free h₀ (rising_strict Nat.one_pos hk m) hs).unit_lt hs.chain
  have hrank : ranks M m = b := hs.diagonal.rank
  rcases lt_trichotomy m k with hmk|hmk|hmk
  · have hle : unitCount s ≤ below (ranks M) m k := by
      by_cases h : 1 < k
      · exact S.rising_upper_one h₀ hk (Or.inl h) hs
      · have hm : m = 0 := by omega
        rw [hm,h₀] at hrank
        omega
    rw [below,if_neg (not_le.mpr hmk)] at hle ⊢
    omega
  · subst m
    rw [below,if_pos (le_refl _),Nat.sub_self,h₀]
    by_cases h : 2 ≤ k
    · exact S.rising_boundary h₀ hg.one h hs
    · have hk' : k = 1 := by omega
      have he := S.rank_step 0
      rw [h₀,hg.one] at he
      change 1 + 0 = ranks M 1 at he
      rw [hk'] at hrank ⊢
      have hu : unitCount s = 0 := by omega
      rw [hu]
      decide
  · have hle := S.rising_upper_one h₀ hk (Or.inr (by omega)) hs
    have hge := S.unit_bound h₀ (rising_monic _ _) (rising_degree _ _) hk hmk.le
      (S.terminal_gaps h₀ Nat.one_pos (Nat.sub_pos_of_lt hmk) hg.monotone) hs
    rw [below,if_pos hmk.le] at hle ⊢
    rw [epsilon,if_neg (by omega),Nat.sub_zero]
    exact le_antisymm hle hge

theorem rising_units (h₀ : ranks M 0 = 1) (hr : 0 < r)
    (hg : r = 1 → YoungGaps (ranks M)) (hk : 0 < k)
    (hs : Smith (criticalMatrix (S.W m) r m (rising r k)) s) :
    unitCount s = below (ranks M) m k - epsilon r (m+k) k := by
  by_cases he : r = 1
  · subst r
    exact S.rising_units_one h₀ (hg rfl) hk hs
  let h := Nat.le_add_right m k
  have hw : 0 < (Walk.risingWord h).downs := by rwa [Walk.risingWord_downs,Nat.add_sub_cancel_left]
  have hw' : (Walk.risingWord h).poly r = rising r k := by
    rw [Walk.risingWord_poly,Nat.add_sub_cancel_left]
  rw [← hw'] at hs
  have hu := S.word_units h₀ (by omega) _ hw hs
  rw [Walk.risingWord_downs,Nat.add_sub_cancel_left] at hu
  simp [epsilon,he,hu]

end System
end Critical
