import BlocksMidpoint
import BlocksSkolem

/-!
# A quadratic parameter bound and eventual arithmetic progressions

The Skolem orders alone suffice for a progression of parameters. To
stay at the exact square of the enlarged order in even cardinality we
also use the midpoint rule when the label order is prime to three.
-/
namespace TorsionRealization
open scoped Classical
noncomputable section
variable {A H : Type} [AddCommGroup A] [Fintype A] [AddCommGroup H]
  (ha : 3 ≤ Fintype.card A) (hz : ∑ a : A, a = 0)
  (π : A →+ H) (onto : Function.Surjective π)

include ha hz π onto in
theorem skolem_quotient (m : ℕ) (hm : Fintype.card A ≤ 6*m) :
    Realized (Fintype.card A * (6*m)) H := by
  obtain ⟨X,_,card,⟨s⟩⟩ := Skolem.exists_of_six m (by omega)
  have h := from_steiner s ha hz (by omega) (by rw [card,Nat.odd_iff]; omega) π onto
  rwa [card,Nat.add_sub_cancel] at h

include ha hz π onto in
theorem even_quotient (he : Even (Fintype.card A)) :
    Realized (Fintype.card A ^ 2) H := by
  rw [pow_two]
  rw [Nat.even_iff] at he
  by_cases hc : 3 ∣ Fintype.card A
  · have h : Fintype.card A = 6*(Fintype.card A/6) := by omega
    have p := skolem_quotient ha hz π onto (Fintype.card A/6) (by omega)
    rwa [← h] at p
  let n := Fintype.card A + 1
  have ho : Odd n := by rw [Nat.odd_iff]; dsimp [n]; omega
  have hr := from_rule (Midpoint.rule ho hc) ha hz
    (by rw [ZMod.card]; exact Nat.lt_succ_self _) (by rwa [ZMod.card]) π onto
  rwa [ZMod.card,show n - 1 = Fintype.card A from Nat.add_sub_cancel _ _] at hr

/-- Corollary on the improved parameter bound. -/
theorem quadratic_torsion (H : Type) [AddCommGroup H] [Finite H] [Nontrivial H] :
    ∃ r, Realized r H ∧ r ≤ 4 * (Nat.card H)^2 := by
  letI := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  obtain ⟨A,_,_,π,hπ,ha,hz,hc⟩ := envelope H
  rcases hc with hc|⟨he,hc⟩
  · let m := Fintype.card A / 6 + 1
    have hl : Fintype.card A ≤ 6*m := by dsimp [m]; omega
    have hu : 6*m ≤ 4 * Fintype.card A := by dsimp [m]; omega
    refine ⟨_,skolem_quotient ha hz π hπ m hl,?_⟩
    rw [← hc, show 4 * (Fintype.card A)^2 = Fintype.card A * (4 * Fintype.card A) by ring]
    exact Nat.mul_le_mul_left _ hu
  · refine ⟨_,even_quotient ha hz π hπ (by rw [hc]; exact even_two.mul_right _),?_⟩
    rw [hc]
    exact le_of_eq (by ring)

include ha hz π onto in
/-- A common progression works for *all* quotient groups of a fixed
label group. The bound and modulus here are completely explicit. -/
theorem eventual_quotients (r : ℕ) (hr : Fintype.card A ^ 2 ≤ r)
    (hd : (Fintype.card A * 6) ∣ r) : Realized r H := by
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_assoc]
  apply skolem_quotient ha hz π onto
  rw [pow_two,Nat.mul_assoc] at hr
  exact Nat.le_of_mul_le_mul_left hr (by omega)

end
end TorsionRealization
