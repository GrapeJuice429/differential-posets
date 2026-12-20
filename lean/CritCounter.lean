import CritInduced

/-!
# The boundary counterexamples and the interior gcd criterion

The family `U^(n-1) D^(n-1) U D` gives a first Smith entry of `n` in every
rank at least two. For shorter words, a common divisor of the nonleading
nonconstant coefficients and the adjusted constant attains the unit bound.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {n k b ℓ : ℕ} {s : Fin b → ℕ} {F : ℤ[X]} {c : ℕ → ℕ}

/-- The word first applies `UD` and then `U^(n-1)D^(n-1)`. -/
def mixedWord (hn : 1 ≤ n) : Walk n n :=
  Walk.ascend hn (Walk.descend hn (Walk.fallingWord (Nat.sub_le n 1)))

theorem mixedWord_downs (hn : 1 ≤ n) : (mixedWord hn).downs = n := by
  rw [mixedWord,Walk.ascend_downs,Walk.descend_downs,Walk.fallingWord_downs,Nat.sub_sub_self hn]
  omega

theorem mixedWord_poly (hn : 1 ≤ n) : (mixedWord hn).poly 1 =
    falling 1 n + C (↑(n-1 : ℕ) : ℤ) * falling 1 (n-1) := by
  have he := Walk.fallingWord_poly hn 1
  rw [Walk.fallingWord,Walk.ascend_poly,Walk.descend_poly,Walk.poly,one_mul] at he
  rw [mixedWord,Walk.ascend_poly,Walk.descend_poly,he,Walk.fallingWord_poly,Nat.sub_sub_self hn]
  have hf : falling 1 1 = X := by simp [falling_succ]
  rw [hf]
  have h : falling 1 n = falling 1 (n-1) * (X - C (↑(n-1 : ℕ) : ℤ)) := by
    simpa only [Nat.sub_add_cancel hn,Nat.cast_one,one_mul] using falling_succ 1 (n-1)
  rw [h]
  ring

def mixedCoeff (n i : ℕ) : ℕ := if i = n then 1 else if i = n-1 then n-1 else 0

theorem mixed_normal (hn : 1 ≤ n) :
    (mixedWord hn).poly 1 =
      ∑ i ∈ range (n+1), C (mixedCoeff n i : ℤ) * falling 1 i := by
  rw [mixedWord_poly,sum_range_succ,
    sum_eq_single_of_mem (n-1) (mem_range.mpr (by omega))]
  · simp [mixedCoeff,show n-1 ≠ n by omega,add_comm]
  · intro i hi h
    simp [mixedCoeff,h,(mem_range.mp hi).ne]

theorem mixed_gcd (hn : 1 ≤ n) : boundaryGcd n (mixedCoeff n) = n := by
  have hz : (Ico 1 (n-1)).gcd (mixedCoeff n) = 0 := by
    apply Finset.gcd_eq_zero_iff.mpr
    intro i hi
    obtain ⟨_,hi⟩ := mem_Ico.mp hi
    rw [mixedCoeff,if_neg (by omega),if_neg hi.ne]
  rw [boundaryGcd,hz,Nat.gcd_zero_left,mixedCoeff,if_neg (by omega),if_pos rfl,Nat.sub_add_cancel hn]

def interiorGcd (n k : ℕ) (F : ℤ[X]) (c : ℕ → ℕ) :=
  Nat.gcd ((Ico 1 k).gcd c) (F.eval (n : ℤ) - (c 0 : ℤ)).natAbs

theorem interior_reduction (hk : 0 < k) (hc : c k = 1)
    (he : F = ∑ i ∈ range (k+1), C (c i : ℤ) * falling 1 i)
    (hd : ℓ ∣ interiorGcd n k F c) :
    reducePoly ℓ (centered 1 n F) = reducePoly ℓ (falling 1 k) := by
  rw [interiorGcd,Nat.dvd_gcd_iff,Finset.dvd_gcd_iff,← Int.natCast_dvd] at hd
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd.2
  rw [Int.cast_sub,sub_eq_zero] at hx
  have hz : reducePoly ℓ (∑ i ∈ Ico 1 k, C (c i : ℤ) * falling 1 i) = 0 := by
    rw [reducePoly_zero]
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (C.map_dvd (Int.natCast_dvd_natCast.mpr (hd.1 i hi))) _
  have hf : reducePoly ℓ F = C ((↑(c 0 : ℤ)) : ZMod ℓ) + reducePoly ℓ (falling 1 k) := by
    rw [he,sum_range_succ,← sum_range_add_sum_Ico _ hk,sum_range_one,falling_zero,
      mul_one,hc,Nat.cast_one,_root_.map_one,one_mul,_root_.map_add,_root_.map_add,
      reducePoly_C,hz,add_zero]
  rw [centered,Nat.cast_one,one_mul,_root_.map_sub,hf,reducePoly_C,hx,add_sub_cancel_left]

namespace System
variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M 1)

theorem mixed_first (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0) (hn : 2 ≤ n)
    (hs : Smith (criticalMatrix (S.W n) 1 n ((mixedWord (by omega : 1 ≤ n)).poly 1)) s) :
    s ⟨0,S.smith_size_pos h₀ hs⟩ = n ∧ unitCount s = 0 := by
  have hh : 1 ≤ n := by omega
  have he := S.boundary_first h₀ h₁ hn ((mixedWord hh).monic 1)
    (((mixedWord hh).natDegree_poly 1).trans (mixedWord_downs hh))
    (show mixedCoeff n n = 1 by simp [mixedCoeff]) (mixed_normal hh) hs
  rw [mixed_gcd hh] at he
  exact ⟨he,(hs.chain.unitCount_zero _).mpr (by rw [he]; omega)⟩

theorem mixed_action (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0) (hn : 2 ≤ n) :
    (mixedWord (by omega : 1 ≤ n)).run S = (n : ℤ) •
      (S.upPower n n).comp (S.downPower n n) := by
  have hg : ∀ j, 2 ≤ j → j ≤ n → 0 < gap (ranks M) j := by
    intro j hj _
    have hl := S.gap_bound h₀ (by omega : 0 < j) (by omega)
    simpa [gap_at_zero,h₀] using hl
  have ha := S.annihilator h₀ n
  rw [boundary_poly h₀ h₁ hg hn,boundary_difference (by omega),_root_.map_sub,sub_eq_zero] at ha
  have he := S.raise_lower (Nat.sub_le n n)
  rw [Nat.sub_sub_self le_rfl] at he
  rw [Walk.run_eq_aeval,mixedWord_poly,upPower,downPower,he,_root_.map_add,_root_.map_mul,← ha]
  ext x
  rw [LinearMap.add_apply,Module.End.mul_apply,apply_const,LinearMap.smul_apply]
  nth_rw 1 [← one_smul ℤ (aeval (S.W n) (falling 1 n) x)]
  rw [← add_smul,show 1 + (↑(n-1 : ℕ) : ℤ) = n by omega]

theorem interior_exact (h₀ : ranks M 0 = 1) (hg : YoungGaps (ranks M))
    (hk : 0 < k) (hn : k < n) (hm : F.Monic) (hf : F.natDegree = k)
    (hc : c k = 1) (he : F = ∑ i ∈ range (k+1), C (c i : ℤ) * falling 1 i)
    (hd : 1 < interiorGcd n k F c) (hs : Smith (criticalMatrix (S.W n) 1 n F) s) :
    unitCount s = ranks M (n-k) := by
  obtain ⟨ℓ,hℓ,hdiv⟩ := Nat.exists_prime_and_dvd hd.ne'
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  have hle := S.unit_upper h₀ (interior_reduction hk hc he hdiv) hs
  rw [below,if_pos hn.le] at hle
  exact le_antisymm hle (S.unit_bound h₀ hm hf hk hn.le
    (S.terminal_gaps h₀ Nat.one_pos (Nat.sub_pos_of_lt hn) hg.monotone) hs)

theorem rank_two_mixed {s : Fin 2 → ℕ} (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0)
    (hs : Smith (criticalMatrix (S.W 2) 1 2 ((mixedWord (by decide : 1 ≤ 2)).poly 1))
      (s : Fin 2 → ℕ)) : s 0 = 2 ∧ s 1 = 0 ∧ unitCount s = 0 := by
  obtain ⟨h₂,hu⟩ := S.mixed_first h₀ h₁ le_rfl hs
  have h := S.critical_one_free h₀
    (show TopValue 1 2 _ from (mixedWord (by decide : 1 ≤ 2)).strict_top Nat.one_pos
      (by rw [mixedWord_downs]; decide)) hs
  exact ⟨h₂,(h.2 1).mpr rfl,hu⟩

theorem rank_two_rising (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0)
    {t : Fin 2 → ℕ} (ht : Smith (criticalMatrix (S.W 2) 1 2 (rising 1 2)) t) :
    t 0 = 5 ∧ t 1 = 0 ∧ unitCount t = 0 := by
  have he := S.boundary_first h₀ h₁ le_rfl (rising_monic 1 2) (rising_degree 1 2)
    (risingCoeff_self 2) (rising_eq_sum 2) ht
  rw [rising_boundary_two] at he
  have hz := S.critical_one_free h₀ (rising_strict Nat.one_pos (by decide : 0 < 2) 2) ht
  exact ⟨he,(hz.2 1).mpr rfl,(ht.chain.unitCount_zero _).mpr (by rw [he]; decide)⟩

end System
end Critical
