import CritBoundary
import CritInducedGroup
import TowerRising
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Powers of the up and down operators

The two evaluations at the top agree with the induced index. We compute
the common-prime reductions for both orders of the rectangular maps.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {r n m k ℓ b : ℕ}

/-- Dimension of the induced permutation representation. -/
def inducedIndex (r n k : ℕ) := r^k * n.descFactorial k

theorem inducedIndex_factorial (r : ℕ) (h : k ≤ n) :
    inducedIndex r n k = r^k * (n.factorial / (n-k).factorial) := by
  rw [inducedIndex,Nat.descFactorial_eq_div h]

theorem falling_top (r : ℕ) (h : k ≤ n) :
    (falling r k).eval ((r : ℤ)*n) = (inducedIndex r n k : ℤ) := by
  rw [falling,eval_prod,inducedIndex,Nat.descFactorial_eq_prod_range,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_prod,show (r : ℤ)^k = ∏ _i ∈ range k, (r : ℤ) by rw [prod_const,card_range],← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [eval_sub,eval_X,eval_C,← mul_sub,Nat.cast_sub ((mem_range.mp hi).le.trans h)]

theorem rising_top (r m k : ℕ) :
    (rising r k).eval ((r : ℤ)*m) = (inducedIndex r (m+k) k : ℤ) := by
  rw [rising,eval_prod,inducedIndex,Nat.add_descFactorial_eq_ascFactorial,
    Nat.ascFactorial_eq_prod_range,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,
    show (r : ℤ)^k = ∏ _i ∈ range k, (r : ℤ) by rw [prod_const,card_range],
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [eval_add,eval_X,eval_C]
  push_cast
  ring

theorem rising_monic (r k : ℕ) : (rising r k).Monic := by
  have h := (Walk.risingWord (Nat.zero_le k)).monic r
  simpa only [Walk.risingWord_poly,Nat.sub_zero] using h

@[simp] theorem rising_degree (r k : ℕ) : (rising r k).natDegree = k := by
  simpa only [Walk.risingWord_poly,Walk.risingWord_downs,Nat.sub_zero] using
    (Walk.risingWord (Nat.zero_le k)).natDegree_poly r

theorem falling_strict (hr : 0 < r) (hk : 0 < k) (hn : k ≤ n) :
    TopValue r n (falling r k) := by
  let h := Nat.sub_le n k
  have hw : 0 < (Walk.fallingWord h).downs := by rwa [Walk.fallingWord_downs,Nat.sub_sub_self hn]
  have he : TopValue r n ((Walk.fallingWord h).poly r) := (Walk.fallingWord h).strict_top hr hw
  rwa [Walk.fallingWord_poly,Nat.sub_sub_self hn] at he

theorem rising_strict (hr : 0 < r) (hk : 0 < k) (m : ℕ) :
    TopValue r m (rising r k) := by
  let h := Nat.le_add_right m k
  have hw : 0 < (Walk.risingWord h).downs := by rwa [Walk.risingWord_downs,Nat.add_sub_cancel_left]
  have he : TopValue r m ((Walk.risingWord h).poly r) := (Walk.risingWord h).strict_top hr hw
  rwa [Walk.risingWord_poly,Nat.add_sub_cancel_left] at he

theorem reduce_centered_of_dvd {F : ℤ[X]} (h : (ℓ : ℤ) ∣ F.eval ((r : ℤ)*n)) :
    reducePoly ℓ (centered r n F) = reducePoly ℓ F := by
  rw [centered,_root_.map_sub,reducePoly_C,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h,
    _root_.map_zero,sub_zero]

theorem reduce_centered_falling (hn : k ≤ n) (hd : ℓ ∣ inducedIndex r n k) :
    reducePoly ℓ (centered r n (falling r k)) = reducePoly ℓ (falling r k) :=
  reduce_centered_of_dvd (by rw [falling_top _ hn]; exact Int.natCast_dvd_natCast.mpr hd)

/-- Reversing the factors and shifting by a multiple of the modulus. -/
theorem rising_to_falling (r : ℕ) (h : ℓ ∣ k) :
    reducePoly ℓ (rising r k) = reducePoly ℓ (falling r k) := by
  rw [rising,falling,← prod_range_reflect (fun i => X - C ((r : ℤ) * i)) k,
    _root_.map_prod,_root_.map_prod]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he : ((↑i : ZMod ℓ)+1) + ((k-1-i : ℕ) : ZMod ℓ) = 0 := by
    rw [← Nat.cast_succ,← Nat.cast_add,show i+1+(k-1-i) = k by omega,
      (ZMod.natCast_eq_zero_iff _ _).mpr h]
  rw [_root_.map_add,_root_.map_sub,reducePoly_X,reducePoly_C,reducePoly_C,Int.cast_mul,
    Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Int.cast_one,Int.cast_natCast,
    eq_neg_of_add_eq_zero_left he,mul_neg,_root_.map_neg,sub_eq_add_neg]

theorem reduce_centered_rising (r m : ℕ) (hk : 0 < k) (h : ℓ ∣ k) :
    reducePoly ℓ (centered r m (rising r k)) = reducePoly ℓ (falling r k) := by
  rw [reduce_centered_of_dvd, rising_to_falling _ h]
  rw [rising_top,Int.natCast_dvd_natCast,inducedIndex]
  exact dvd_mul_of_dvd_right (dvd_trans h (dvd_trans (Nat.dvd_factorial hk le_rfl)
    (Nat.factorial_dvd_descFactorial _ _))) _

theorem reduce_rising_one (h : ℓ ∣ m) :
    reducePoly ℓ (centered 1 m (rising 1 1)) = reducePoly ℓ (falling 1 1) := by
  have he : centered 1 m (rising 1 1) = X - C (m : ℤ) := by
    rw [centered,rising_succ,rising_zero,one_mul,eval_add,eval_X,eval_C,
      Nat.cast_one,one_mul]
    simp only [_root_.map_add,one_mul]
    abel
  rw [he,_root_.map_sub,reducePoly_X,reducePoly_C,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr h,_root_.map_zero,sub_zero]
  simp [falling_succ]

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] (S : System M r)

theorem falling_matrix (h : m ≤ n) :
    criticalMatrix (S.W n) r n (falling r (n-m)) =
      productMap (S.raise h) (S.lower h) (inducedIndex r n (n-m)) := by
  rw [criticalMatrix,falling_top _ (Nat.sub_le _ _),productMap,S.raise_lower]

theorem rising_matrix (h : m ≤ n) :
    criticalMatrix (S.W m) r m (rising r (n-m)) =
      productMap (S.lower h) (S.raise h) (inducedIndex r n (n-m)) := by
  rw [criticalMatrix,rising_top,Nat.add_sub_of_le h,productMap,S.lower_raise]

end System
end Critical
