import SmallSaturation
import SmallFour

/-!
# No order-four element at twelve

For labels modulo four there are two odd signs. Their total multiplicity
is even at every point, so the extra capacity condition for a single
occurrence is vacuous. Saturation would leave an odd number of labels
equal to two and equal odd-sign multiplicities, contradicting the zero sum.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {D : Diagram 12 P V B}
  {a : V → ZMod 4} {i : P}

theorem odd_unit : OddDirection reduce2 1 := ⟨by decide, by decide⟩

theorem Solution.four_space (ha : D.Solution a) : D.ExtraSpace a 1 := by
  intro e _ _ i _ hm
  have hb : D.Solution (binaryImage a) := ha.map reduce2
  have hv := Nat.even_iff.mp (hb.binary_even i)
  have hs : D.mass a i 1 = D.valence (binaryImage a) i := D.odd_mass a i odd_unit.proj
  omega

theorem Solution.four_balance (ha : D.Solution a) (hs : D.Saturated reduce2 a 1 i) :
    False := by
  have hsum := D.split_sum odd_unit.neg a i id
  simp only [id_eq, ha.live_zero, hs.balance, smul_neg, add_neg_cancel, zero_add] at hsum
  have hh : ∀ f ∈ D.apart a i 1, a f = 2 := by
    intro f hf
    obtain ⟨hf', hne⟩ := D.mem_apart.mp hf
    exact (by decide : ∀ x : ZMod 4, x ≠ 0 → ¬(x = 1 ∨ x = -1) → x = 2)
      _ (D.mem_live.mp hf').2 hne
  rw [sum_eq_card_nsmul hh] at hsum
  have h := D.apart_card odd_unit.neg a i
  rw [hs.full, mass, hs.balance] at h
  have ho : Odd (D.apart a i 1).card := by rw [← Nat.not_even_iff_odd, Nat.even_iff]; omega
  obtain ⟨m, hm⟩ := ho
  rw [hm, add_smul, one_smul, mul_nsmul, show (2 : ℕ) • (2 : ZMod 4) = 0 by decide,
    smul_zero, zero_add] at hsum
  exact (by decide : (0 : ZMod 4) ≠ 2) hsum

theorem Solution.twelve_reduction (ha : D.Solution a) : binaryImage a = 0 := by
  funext e
  by_contra he
  change reduce2 (a e) ≠ 0 at he
  have hx : a e ≠ 0 := fun h => he (by rw [h, map_zero])
  have hs := (reduce2_sign _ _ odd_unit.proj).mp he
  obtain ⟨i, hi⟩ := D.line_nonempty e
  have hm := D.mem_signed.mpr ⟨D.mem_live.mpr ⟨D.mem_line.mp hi, hx⟩, hs⟩
  exact ha.four_balance (ha.saturated odd_unit ha.four_space hm)

theorem Solution.twelve_four (ha : D.Solution a) : (2 : ℕ) • a = 0 := by
  funext e
  exact (reduce2_zero _).mp (congrFun ha.twelve_reduction e)

end
end TorsionRealization.Small.Diagram
