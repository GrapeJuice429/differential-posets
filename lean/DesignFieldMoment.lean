import DesignFieldCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Lemmas

/-!
# First and second moments of the colored neighborhoods

For two distinct targets u and v, equal colors at a source x imply that
(x-u)/(x-v) belongs to H. The ratio determines the source. This simple
injection is enough for a uniform second-moment bound.
-/

noncomputable section
namespace TorsionRealization.Design.Palette
open Finset
open scoped Classical
variable {F C : Type} [Field F] [Fintype F] [Fintype C] (P : Palette F C)

def Adj (x u : F) (c : C) : Prop := x ≠ u ∧ P.color (x-u) = c

def neighbors (A : Finset F) (x : F) (c : C) := A.filter fun u => P.Adj x u c

def hit (p : F × C) (u : F) : ℤ := if P.Adj p.1 u p.2 then 1 else 0

def degree (A : Finset F) (p : F × C) : ℤ := (P.neighbors A p.1 p.2).card

theorem degree_sum (A : Finset F) (p : F × C) :
    P.degree A p = ∑ u ∈ A, P.hit p u := by
  rw [degree,neighbors]
  exact (Finset.sum_boole _ _).symm

theorem hits (u x : F) :
    ∑ c, P.hit (x,c) u = if x ≠ u then (1 : ℤ) else 0 := by
  by_cases h : x = u <;> simp [hit,Adj,h]

theorem first (A : Finset F) :
    ∑ p, P.degree A p = (A.card : ℤ) * (Fintype.card F - 1 : ℤ) := by
  simp_rw [degree_sum]
  rw [sum_comm]
  have he (u : F) : ∑ p, P.hit p u = (Fintype.card F - 1 : ℤ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hits]
    rw [sum_boole,filter_ne',card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  simp_rw [he,sum_const,nsmul_eq_mul]

def coincident (u v : F) :=
  univ.filter fun x => x ≠ u ∧ x ≠ v ∧ P.color (x-u) = P.color (x-v)

theorem coincident_bound {u v : F} (h : u ≠ v) :
    (P.coincident u v).card ≤ P.H.card := by
  apply card_le_card_of_injOn (fun x => (x-u)/(x-v))
  · intro x hx
    obtain ⟨_,hu,hv,he⟩ := mem_filter.mp hx
    obtain ⟨a,ha,hx⟩ := (P.same _ _ (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)).mp he
    change (x-u)/(x-v) ∈ P.H
    rwa [div_eq_iff (sub_ne_zero.mpr hv) |>.mpr hx]
  intro x hx y hy he
  have hxv := (mem_filter.mp hx).2.2.1
  have hyv := (mem_filter.mp hy).2.2.1
  have hh := (div_eq_div_iff (sub_ne_zero.mpr hxv) (sub_ne_zero.mpr hyv)).mp he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-y)*(u-v) = 0 from by
    calc
      _ = (x-u)*(y-v)-(y-u)*(x-v) := by ring
      _ = 0 := sub_eq_zero.mpr hh)).resolve_right
  exact sub_ne_zero.mpr h

theorem pair_hits (u v : F) :
    ∑ p, P.hit p u * P.hit p v = ((P.coincident u v).card : ℤ) := by
  rw [Fintype.sum_prod_type,coincident,← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases h : x = u
  · simp [hit,Adj,h]
  by_cases k : x = v
  · simp [hit,Adj,k]
  simp only [hit,Adj,h,k,ne_eq,not_false_eq_true,true_and,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_ite_eq]
  simp [eq_comm]

theorem pair_bound (u v : F) :
    ∑ p, P.hit p u * P.hit p v ≤ (if u = v then (Fintype.card F : ℤ) else 0) + P.H.card := by
  rw [pair_hits]
  split
  · exact le_add_of_le_of_nonneg (by exact_mod_cast (card_le_univ _)) (Int.natCast_nonneg _)
  · rename_i h
    rw [zero_add]
    exact_mod_cast P.coincident_bound h

theorem second (A : Finset F) :
    ∑ p, (P.degree A p)^2 ≤ (A.card : ℤ) * (Fintype.card F + (A.card : ℤ)*P.H.card) := by
  have h (p : F × C) : (P.degree A p)^2 =
      ∑ u ∈ A, ∑ v ∈ A, P.hit p u * P.hit p v := by
    rw [degree_sum,pow_two,sum_mul]
    simp_rw [mul_sum]
  simp_rw [h]
  rw [sum_comm]
  calc
    _ ≤ ∑ _u ∈ A, ((Fintype.card F : ℤ) + (A.card : ℤ) * P.H.card) := by
      apply sum_le_sum
      intro u hu
      rw [sum_comm]
      have he := sum_le_sum (s := A) (fun v _ => P.pair_bound u v)
      rwa [sum_add_distrib,sum_ite_eq,if_pos hu,sum_const,nsmul_eq_mul] at he
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end TorsionRealization.Design.Palette
