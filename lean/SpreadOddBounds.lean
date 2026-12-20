import SpreadBose
import MarkedActual

/-! # Exact parameter choices in the quadratic bound -/

namespace TorsionRealization.Paper
open TorsionRealization
noncomputable section

/-- Exact sizes of the shifted-star construction in the proof of §2.4. -/
theorem shifted_glue_parameters (A : Type) [AddCommGroup A] [Fintype A]
    {h k : ℕ} (hA : Fintype.card A = h) (large : 3 ≤ h)
    (e : Direct.Two A ≃+ (Fin (2*k) → ZMod 2)) :
    let t := if Even h then h+1 else if 3 ∣ h then h+4 else h+2
    Core.Lines.Glued A (h * (t-1)) t ∧
    (Even h → h*(t-1) = h^2) ∧ (Odd h → h*(t-1) ≤ h*(h+3)) := by
  subst h
  dsimp only
  refine ⟨Core.Lines.glue_admissible e large ?_ ?_ ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · simp only [Nat.odd_iff,Nat.even_iff]
    split_ifs <;> omega
  · simp only [Nat.even_iff]
    split_ifs <;> omega
  · intro he
    rw [if_pos he,Nat.add_sub_cancel,pow_two]
  · intro ho
    refine Nat.mul_le_mul_left _ ?_
    split_ifs <;> omega

/-- Stronger parameter stated in the odd case of the proof of Corollary 7. -/
theorem odd_parameter (H : Type) [AddCommGroup H] [Finite H] [Nontrivial H]
    {h : ℕ} (eq : h = Nat.card H) (odd : Odd h) :
    Direct.attains (h * (if 3 ∣ h then h+3 else h+1)) H ∧
    h * (if 3 ∣ h then h+3 else h+1) ≤ h*(h+3) := by
  letI := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at eq
  subst h
  have hz := odd_total (A := H) odd
  rw [Nat.odd_iff] at odd
  have large := Fintype.one_lt_card (α := H)
  have ha : 3 ≤ Fintype.card H := by omega
  refine ⟨Direct.bridge ?_, Nat.mul_le_mul_left _ ?_⟩
  · split
    · rename_i div
      have e : 6*((Fintype.card H + 3)/6) = Fintype.card H + 3 := by omega
      rw [← e]
      exact skolem_quotient ha hz (AddMonoidHom.id H) Function.surjective_id _ (by omega)
    · rename_i nd
      let t := Fintype.card H+2
      have o : Odd t := by rw [Nat.odd_iff]; unfold t; omega
      have a := from_rule (Midpoint.rule o nd) ha hz (by rw [ZMod.card]; unfold t; omega)
        (by rwa [ZMod.card]) (AddMonoidHom.id H) Function.surjective_id
      rw [ZMod.card] at a
      exact a
  · split <;> omega

end
end TorsionRealization.Paper
