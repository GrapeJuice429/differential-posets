import BlocksRealize
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pi

/-!
# Explicit realization of arbitrary finite abelian torsion

Use a ternary vector space for the indices and, in even order, one
additional factor of order two. The latter suffices for cancellation
of the sum of the labels. The block counts here do not require a
parity assumption on the dimension of the two-torsion subgroup.
-/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section
variable {A H X : Type} [AddCommGroup A] [Fintype A] [AddCommGroup H] [Fintype X]

lemma double_total (A : Type) [AddCommGroup A] [Fintype A] : (2:ℕ) • (∑ a : A, a) = 0 := by
  have h : (∑ a : A, a) = -(∑ a : A, a) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.neg A) _ _ fun x => by simp
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.mp h

lemma odd_total (ho : Odd (Fintype.card A)) : ∑ a : A, a = 0 := by
  have hc := card_nsmul_eq_zero (x := ∑ a : A, a)
  obtain ⟨k,hk⟩ := ho
  rw [hk, add_smul,one_smul,Nat.mul_comm,mul_smul,double_total,smul_zero,zero_add] at hc
  exact hc

lemma product_total {B : Type} [AddCommGroup B] [Fintype B]
    (ha : Even (Fintype.card A)) (hb : Even (Fintype.card B)) : ∑ a : A × B, a = 0 := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  apply Prod.ext
  · change AddMonoidHom.fst A B (∑ a : A × B, a) = 0
    rw [map_sum,Fintype.sum_prod_type_right]
    simp only [AddMonoidHom.coe_fst, sum_const, card_univ, hj,← two_mul, Nat.mul_comm 2 j,
      mul_smul,double_total,smul_zero]
  · change AddMonoidHom.snd A B (∑ a : A × B, a) = 0
    rw [map_sum,Fintype.sum_prod_type]
    simp only [AddMonoidHom.coe_snd, sum_const, card_univ, hi,← two_mul, Nat.mul_comm 2 i,
      mul_smul,double_total,smul_zero]

/-- A label group surjecting onto any nontrivial finite abelian group. -/
theorem envelope (H : Type) [AddCommGroup H] [Fintype H] [Nontrivial H] :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (π : A →+ H),
      Function.Surjective π ∧ 3 ≤ Fintype.card A ∧
      (∑ a : A, a) = 0 ∧ (Fintype.card A = Fintype.card H ∨
        (Even (Fintype.card H) ∧ Fintype.card A = 2 * Fintype.card H)) := by
  have hn := Fintype.one_lt_card (α := H)
  rcases Nat.even_or_odd (Fintype.card H) with he|ho
  · refine ⟨H × ZMod 2,inferInstance,inferInstance,AddMonoidHom.fst _ _,
      fun h => ⟨(h,0),rfl⟩,?_,product_total he (by rw [ZMod.card]; exact even_two),
      Or.inr ⟨he,?_⟩⟩
    · rw [Fintype.card_prod,ZMod.card]
      omega
    · rw [Fintype.card_prod,ZMod.card,Nat.mul_comm]
  · refine ⟨H,inferInstance,inferInstance,AddMonoidHom.id H,Function.surjective_id,?_,
      odd_total ho,Or.inl rfl⟩
    rw [Nat.odd_iff] at ho
    omega

theorem from_rule (s : Rule A X) (ha : 3 ≤ Fintype.card A)
    (hz : ∑ a : A, a = 0) (hx : Fintype.card A < Fintype.card X) (ho : Odd (Fintype.card X))
    (π : A →+ H) (onto : Function.Surjective π) :
    Realized (Fintype.card A * (Fintype.card X - 1)) H := by
  obtain ⟨O,_,eq⟩ := exists_subset_card_eq (s := (univ : Finset X))
    (n := Fintype.card X + 1 - Fintype.card A) (by rw [card_univ]; omega)
  let m : Core.Model (Fintype.card A * (Fintype.card X - 1)) A X :=
    ⟨s,O,ha,hz,by omega,by omega,rfl⟩
  apply m.realize_quotient _ π onto
  apply Even.mul_left
  rw [Nat.even_iff]
  rw [Nat.odd_iff] at ho
  omega

theorem from_steiner (s : Steiner X) (ha : 3 ≤ Fintype.card A)
    (hz : ∑ a : A, a = 0) (hx : Fintype.card A < Fintype.card X) (ho : Odd (Fintype.card X))
    (π : A →+ H) (onto : Function.Surjective π) :
    Realized (Fintype.card A * (Fintype.card X - 1)) H :=
  from_rule s.rule ha hz hx ho π onto

abbrev Ternary (j : ℕ) := Fin j → ZMod 3

def affine (j : ℕ) : Steiner (Ternary j) where
  op x y := -(x + y)
  idem x := by
    have eq : (3:ℕ) • x = 0 := by
      ext i
      rw [Pi.smul_apply]
      simpa only [ZMod.card] using card_nsmul_eq_zero (x := x i)
    change (2 + 1 : ℕ) • x = 0 at eq
    rw [add_smul,two_smul,one_smul] at eq
    exact neg_eq_iff_add_eq_zero.mpr eq
  comm x y := by rw [add_comm]
  cancel x y := by abel

lemma card_ternary (j) : Fintype.card (Ternary j) = 3 ^ j := by
  unfold Ternary
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

lemma next_power {h : ℕ} (hh : 1 ≤ h) : ∃ j : ℕ, h < 3 ^ j ∧ 3 ^ j ≤ 3 * h := by
  have ex : ∃ j : ℕ, h < 3 ^ j := ⟨h,Nat.lt_pow_self (by decide)⟩
  let j := Nat.find ex
  have hj : h < 3 ^ j := Nat.find_spec ex
  refine ⟨j,hj,?_⟩
  have hp : 0 < j := Nat.pos_of_ne_zero (by intro h0; rw [h0,pow_zero] at hj; omega)
  have hk : 3 ^ (j - 1) ≤ h := not_lt.mp (Nat.find_min ex (show j-1 < j by omega))
  calc
    _ = 3 ^ (j - 1 + 1) := by rw [Nat.sub_add_cancel hp]
    _ ≤ 3 * h := by rw [pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk

theorem ternary_quotient (ha : 3 ≤ Fintype.card A) (hz : ∑ a : A, a = 0)
    (π : A →+ H) (onto : Function.Surjective π) :
    ∃ r, Realized r H ∧ r < 3 * (Fintype.card A)^2 := by
  obtain ⟨j,lo,hi⟩ := next_power (h := Fintype.card A) (by omega)
  have h := from_steiner (affine j) ha hz (by rwa [card_ternary])
    (by rw [card_ternary]; exact Odd.pow (by decide : Odd 3)) π onto
  rw [card_ternary] at h
  refine ⟨_,h,?_⟩
  have he : 3 * (Fintype.card A)^2 = Fintype.card A * (3 * Fintype.card A) := by ring
  rw [he]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- Proposition on an explicit parameter strictly less than 12 |H|². -/
theorem explicit_torsion (H : Type) [AddCommGroup H] [Finite H] [Nontrivial H] :
    ∃ r, Realized r H ∧ r < 12 * (Nat.card H)^2 := by
  letI := Fintype.ofFinite H
  obtain ⟨A,_,_,π,hπ,ha,hz,hc⟩ := envelope H
  obtain ⟨r,hr,b⟩ := ternary_quotient ha hz π hπ
  refine ⟨r,hr,b.trans_le ?_⟩
  rw [Nat.card_eq_fintype_card]
  rcases hc with hc|⟨_,hc⟩
  · rw [hc]; exact Nat.mul_le_mul_right _ (by decide)
  · rw [hc]; exact le_of_eq (by ring)

/-- The torsion of the third up map ranges over all finite abelian groups. -/
theorem all_torsion (H : Type) [AddCommGroup H] [Finite H] : ∃ r, Realized r H := by
  rcases subsingleton_or_nontrivial H with h|h
  · have hz : ∑ a : ZMod 3, a = 0 := odd_total (by rw [ZMod.card]; decide)
    obtain ⟨r,hr,_⟩ := ternary_quotient (by rw [ZMod.card]) hz (0 : ZMod 3 →+ H)
      (fun x => ⟨0,Subsingleton.elim _ _⟩)
    exact ⟨r,hr⟩
  obtain ⟨r,hr,_⟩ := explicit_torsion H
  exact ⟨r,hr⟩

end
end TorsionRealization
