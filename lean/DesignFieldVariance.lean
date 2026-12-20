import DesignFieldMoment
import Mathlib.Tactic.Positivity

/-!
# Bounding the number of sparse neighborhoods

For any given color, the number of field elements seeing fewer than
a 1/(2J) fraction of a target set of size m is at most 8 J² q / m,
where q is the field order and J is the number of colors.
-/

noncomputable section
namespace TorsionRealization.Design.Palette
open Finset
open scoped Classical
variable {F C : Type} [Field F] [Fintype F] [Fintype C] [Nonempty C] (P : Palette F C)

def error (A : Finset F) (p : F × C) : ℤ := Fintype.card C * P.degree A p - A.card

omit [Nonempty C] in
theorem variance_eq (A : Finset F) :
    ∑ p, (P.error A p)^2 =
      (Fintype.card C : ℤ)^2 * ∑ p, (P.degree A p)^2 -
        2 * Fintype.card C * A.card * ∑ p, P.degree A p +
        (Fintype.card F : ℤ) * Fintype.card C * (A.card : ℤ)^2 := by
  have he (p : F × C) :
      (P.error A p)^2 = (Fintype.card C : ℤ)^2 * (P.degree A p)^2 -
        2 * Fintype.card C * A.card * P.degree A p + (A.card : ℤ)^2 := by
    unfold error
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_prod,Nat.cast_mul]

theorem variance (A : Finset F) :
    ∑ p, (P.error A p)^2 ≤
      2 * (Fintype.card C : ℤ)^2 * Fintype.card F * A.card := by
  let J := (Fintype.card C : ℤ)
  let q := (Fintype.card F : ℤ)
  let m := (A.card : ℤ)
  let H := (P.H.card : ℤ)
  have hs : J*H + 1 = q := by unfold J H q; exact_mod_cast P.size
  have hJ : 1 ≤ J := by unfold J; exact_mod_cast (Fintype.card_pos (α := C))
  have hm : 0 ≤ m := Int.natCast_nonneg _
  have hq : m ≤ q := by unfold m q; exact_mod_cast card_le_univ A
  have hbound : m ≤ J*q := hq.trans (le_mul_of_one_le_left (hm.trans hq) hJ)
  rw [variance_eq,P.first]
  calc
    _ ≤ J^2 * (m*(q+m*H)) - 2*J*m*(m*(q-1)) + q*J*m^2 :=
      add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left (P.second A) (sq_nonneg J)) le_rfl) le_rfl
    _ = J^2*q*m + J*m^2 := by rw [← hs]; ring
    _ ≤ 2 * J^2*q*m := by
      have h := mul_le_mul_of_nonneg_left hbound (mul_nonneg (by omega : 0 ≤ J) hm)
      nlinarith only [h]

def bad (A : Finset F) (c : C) := univ.filter fun x =>
  2 * Fintype.card C * (P.neighbors A x c).card < A.card

omit [Nonempty C] in
theorem bad_term (A : Finset F) (c : C) {x : F} (hx : x ∈ P.bad A c) :
    (A.card : ℤ)^2 ≤ 4 * (P.error A (x,c))^2 := by
  have hh : 2 * (Fintype.card C : ℤ) * P.degree A (x,c) < (A.card : ℤ) := by
    simpa only [degree,Nat.cast_mul,Nat.cast_ofNat] using
      Int.ofNat_lt.mpr (mem_filter.mp hx).2
  have ha : (A.card : ℤ) ≤ -2 * P.error A (x,c) := by
    unfold error
    linarith
  have := pow_le_pow_left₀ (Int.natCast_nonneg _) ha 2
  nlinarith only [this]

omit [Nonempty C] in
theorem bad_sum (A : Finset F) (c : C) :
    (P.bad A c).card * (A.card : ℤ)^2 ≤ 4 * ∑ p, (P.error A p)^2 := by
  calc
    _ = ∑ _x ∈ P.bad A c, (A.card : ℤ)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ P.bad A c, 4 * (P.error A (x,c))^2 :=
      sum_le_sum fun _ h => P.bad_term A c h
    _ ≤ ∑ x, 4 * (P.error A (x,c))^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ ∑ x, ∑ d, 4 * (P.error A (x,d))^2 :=
      sum_le_sum fun x _ => single_le_sum (f := fun d => 4 * (P.error A (x,d))^2)
        (fun _ _ => by positivity) (mem_univ c)
    _ = _ := by rw [Fintype.sum_prod_type,mul_sum]; simp_rw [mul_sum]

theorem bad_bound (A : Finset F) (c : C) :
    (P.bad A c).card * A.card ≤ 8 * (Fintype.card C)^2 * Fintype.card F := by
  by_cases h : A.card = 0
  · simp [h]
  have he : ((P.bad A c).card : ℤ) * A.card * A.card ≤
      (8 * (Fintype.card C : ℤ)^2 * Fintype.card F) * A.card := by
    have hl := P.bad_sum A c
    have hu := P.variance A
    linarith only [hl,hu]
  have hpos : 0 < (A.card : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact_mod_cast (le_of_mul_le_mul_right he hpos)

end TorsionRealization.Design.Palette
