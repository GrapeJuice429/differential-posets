import BinaryRegular

/-!
# All four marked types on common ranks, for multiples of eight

The four consecutive sizes of the active part give all residues modulo
four because the number of forward jumps is odd.
-/
namespace TorsionRealization
open Differential
noncomputable section

namespace Binary

variable {r : ℕ}

lemma odd_square {h : ℕ} (hh : Odd h) : (h : ZMod 4) * h = 1 := by
  obtain ⟨t,rfl⟩ := hh
  push_cast
  exact (by decide : ∀ t : ZMod 4, (2*t+1)*(2*t+1) = 1) _

theorem regular_residues (hr : 16 ≤ r) (hd : 8 ∣ r) (j : ZMod 4) :
    ∃ n, 2*(r/4+1)+1 ≤ n ∧ n ≤ 2*(r/4+1)+4 ∧
      ((n*(r/4+1) : ℕ) : ZMod 4) = j ∧
      Realizes r (regularRanks r (r/4+1)) (n*(r/4+1)) := by
  let h := r/4 + 1
  have eq : r + 4 = 4*h := by unfold h; omega
  have hh : Odd h := by rw [Nat.odd_iff]; unfold h; omega
  let b := 2*h+1
  let k := (j - b*h) * (h : ZMod 4)
  have bound := k.val_lt
  refine ⟨b+k.val,by unfold b h; omega,by unfold b h; omega,?_,
    Regular.realize eq (by omega) (by unfold b; omega) (by unfold b; omega)⟩
  change (((b+k.val)*h : ℕ) : ZMod 4) = j
  rw [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val,add_mul]
  unfold k
  rw [mul_assoc,odd_square hh,mul_one,add_sub_cancel]

/-- The four weights listed for parameter sixteen, with a single rank
sequence at all heights. -/
theorem sixteen :
    let p := regularRanks 16 5
    p 0 = 1 ∧ p 1 = 16 ∧ p 2 = 152 ∧ p 3 = 1328 ∧
    Realizes 16 p 55 ∧ Realizes 16 p 60 ∧ Realizes 16 p 65 ∧ Realizes 16 p 70 := by
  have ex (n : ℕ) (hn : 10 < n) (nr : n ≤ 16) : Realizes 16 (regularRanks 16 5) (n*5) :=
    Regular.realize (by decide) (by decide) hn nr
  refine ⟨?_,?_,?_,?_,ex 11 (by decide) (by decide),ex 12 (by decide) (by decide),
    ex 13 (by decide) (by decide),ex 14 (by decide) (by decide)⟩ <;>
    norm_num [regularRanks,edgeRanks,saved,reflected]

end Binary

/-- Every marked pairing with a distinguished subgroup of order two
occurs on one rank sequence, independent of the target pairing. -/
theorem binary_same_ranks {r : ℕ} (hr : 16 ≤ r) (hd : 8 ∣ r) :
    ∃ p : ℕ → ℕ, ∀ {G : Type*} [AddCommGroup G] (Y : Marked G), (Y.H ≃+ ZMod 2) →
      ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
        Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧ Nonempty (Isometry (ordinaryMarked o) Y) := by
  refine ⟨Binary.regularRanks r (r/4+1),?_⟩
  intro G _ Y e
  obtain ⟨j,hj,_⟩ := RankOne.residue_exists e
  obtain ⟨n,_,_,eq,h⟩ := Binary.regular_residues hr hd j
  rw [← eq] at hj
  exact h.isometry hj

end
end TorsionRealization
