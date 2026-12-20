import SmallCongruence
import SmallNorm

/-!
# Binary weight and the marked Gram torsion

The zero-one lift of the nonzero character on a cyclic transpose cokernel
of order two has squared norm equal to its number of active entries.
The four residues modulo four distinguish the two planes and the two
choices of sign on the cyclic pairing.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function Finset
open scoped Classical

namespace Small
variable {V : Type}

def binaryVector (a : V → ZMod 2) (i : V) : ℤ := if a i ≠ 0 then 1 else 0

theorem binaryVector_cast (a : V → ZMod 2) (i : V) :
    (binaryVector a i : ZMod 2) = a i := by
  unfold binaryVector
  exact (by decide : ∀ x : ZMod 2, ((if x ≠ 0 then 1 else 0 : ℤ) : ZMod 2) = x) _

theorem binaryVector_norm [Fintype V] (a : V → ZMod 2) :
    RankOne.norm (binaryVector a) = ((active a).card : ℤ) := by
  have he (i : V) : binaryVector a i * binaryVector a i = if a i ≠ 0 then (1 : ℤ) else 0 := by
    unfold binaryVector
    split <;> simp
  unfold RankOne.norm
  simp_rw [he]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  unfold active
  ext
  simp

theorem no_four_equiv_two_pair : ¬Nonempty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
  rintro ⟨e⟩
  have h : (2 : ℕ) • (1 : ZMod 4) = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    exact (by decide : ∀ x : ZMod 2 × ZMod 2, (2 : ℕ) • x = 0) _
  exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) h

end Small

namespace Prefix
open Small
variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] [DecidableEq P] [DecidableEq V]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} {r : ℕ} (h : Prefix r D C)

def labels {G : Type*} [AddCommGroup G] (e : Cok Cᵀ ≃+ G) : V → G :=
  fun i => e (cls C i)

def binaryWeight (e : Cok Cᵀ ≃+ ZMod 2) := (active (labels e)).card

variable (e : Cok Cᵀ ≃+ ZMod 2)

include h

theorem binary_congruence : 8 ∣ r * binaryWeight e := (h.labeled e).binary_weight

theorem binary_marked_plane (k : ℤ)
    (hw : (binaryWeight e : ℤ) ≡ k * 2 [ZMOD 4]) :
    Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) k)) := by
  apply RankOne.plane_unshifted C h.injective e (binaryVector (labels e))
    (binaryVector_cast _) (by decide)
  rw [binaryVector_norm]
  exact hw

theorem binary_hyperbolic (hw : 4 ∣ binaryWeight e) :
    Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 0)) := by
  apply h.binary_marked_plane e
  rw [zero_mul, Int.modEq_zero_iff_dvd]
  omega

theorem binary_cyclic (hw : binaryWeight e ≡ 1 [MOD 4]) :
    Nonempty (Isometry (gramMarked C h.injective) (squareCyclic 2 (by decide))) := by
  apply RankOne.cyclic C h.injective e (binaryVector (labels e)) (binaryVector_cast _) (by decide)
  rw [binaryVector_norm]
  norm_num
  exact_mod_cast (Int.natCast_modEq_iff.mpr hw)

theorem binary_negative (hw : binaryWeight e ≡ 3 [MOD 4]) :
    Nonempty (Isometry (gramMarked C h.injective) (squareCyclic 2 (by decide)).negate) := by
  apply RankOne.negative C h.injective e (binaryVector (labels e)) (binaryVector_cast _) (by decide)
  rw [binaryVector_norm, Int.modEq_iff_dvd]
  change 4 ∣ -1 - (binaryWeight e : ℤ)
  rw [Nat.modEq_iff_dvd] at hw
  omega

theorem binary_even_planes (hw : Even (binaryWeight e)) :
    Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 0)) ∨
    Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 1)) := by
  by_cases h0 : 4 ∣ binaryWeight e
  · exact Or.inl (h.binary_hyperbolic e h0)
  · right
    apply h.binary_marked_plane e
    rw [Int.modEq_iff_dvd]
    rw [Nat.even_iff] at hw
    omega

theorem binary_even_group (hw : Even (binaryWeight e)) :
    Nonempty (TorCok (C * Cᵀ) ≃+ ZMod 2 × ZMod 2) := by
  rcases h.binary_even_planes e hw with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;> exact ⟨f.toAddEquiv⟩

theorem binary_odd_group (hw : Odd (binaryWeight e)) :
    Nonempty (TorCok (C * Cᵀ) ≃+ ZMod 4) := by
  rw [← Nat.not_even_iff_odd, Nat.even_iff] at hw
  have h' : binaryWeight e ≡ 1 [MOD 4] ∨ binaryWeight e ≡ 3 [MOD 4] := by
    unfold Nat.ModEq
    omega
  rcases h' with h1 | h3
  · obtain ⟨f⟩ := h.binary_cyclic e h1
    exact ⟨f.toAddEquiv⟩
  · obtain ⟨f⟩ := h.binary_negative e h3
    exact ⟨f.toAddEquiv⟩

theorem binary_cyclic_iff :
    Nonempty (TorCok (C * Cᵀ) ≃+ ZMod 4) ↔ Odd (binaryWeight e) := by
  refine ⟨?_, h.binary_odd_group e⟩
  rintro ⟨f⟩
  rw [← Nat.not_even_iff_odd]
  intro he
  obtain ⟨g⟩ := h.binary_even_group e he
  exact no_four_equiv_two_pair ⟨f.symm.trans g⟩

theorem binary_plane_iff :
    Nonempty (TorCok (C * Cᵀ) ≃+ ZMod 2 × ZMod 2) ↔ Even (binaryWeight e) := by
  refine ⟨?_, h.binary_even_group e⟩
  rintro ⟨f⟩
  by_contra hn
  obtain ⟨g⟩ := h.binary_odd_group e (Nat.not_even_iff_odd.mp hn)
  exact no_four_equiv_two_pair ⟨g.symm.trans f⟩

include e in
theorem binary_cyclic_parameter (hg : Nonempty (TorCok (C * Cᵀ) ≃+ ZMod 4)) :
    8 ∣ r := by
  have hw := (h.binary_cyclic_iff e).mp hg
  have hd := h.binary_congruence e
  have hc : Nat.Coprime 8 (binaryWeight e) := by
    have h2 : Nat.Coprime 2 (binaryWeight e) := Nat.coprime_two_left.mpr hw
    exact h2.pow_left 3
  exact hc.dvd_of_dvd_mul_right hd

omit h in
theorem twelve_binary_planes (h : Prefix 12 D C) (e : Cok Cᵀ ≃+ ZMod 2) :
    Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 0)) ∨
    Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 1)) := by
  apply h.binary_even_planes e
  have := h.binary_congruence e
  rw [Nat.even_iff]
  omega

end Prefix
end
end TorsionRealization
