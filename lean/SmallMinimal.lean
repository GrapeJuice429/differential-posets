import SmallGroup
import SmallEleven
import SmallNineMatching
import SmallFour

/-!
# The first possible parameters

We now apply the preceding incidence arguments to the integral cokernels.
The first possible nonzero up-map torsion is at eight. Below twelve all
torsion is killed by two, and can occur only at eight and ten, with just
one nonzero element there.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function Differential

namespace Prefix
open Small

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] [DecidableEq P] [DecidableEq V]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} {r : ℕ} (h : Prefix r D C)

include h

theorem below_eight (hr : r < 8) : Subsingleton (TorCok C) := by
  apply subsingleton_of_zero
  intro x
  have hx := h.annihilate x
  by_cases hs : r < 6
  · apply h.no_torsion_of_no_solutions h.pos _ hx
    intro a ha
    funext e
    by_contra he
    exact (Nat.not_le_of_gt hs) (ha.parameter_six he)
  have hr' : r = 6 ∨ r = 7 := by omega
  rcases hr' with rfl | rfl
  · rw [show 6 = 3 * 2 by decide, mul_nsmul] at hx
    have ht := h.no_torsion_of_no_solutions (by decide : 0 < 2)
      (fun _ ha => ha.binary_small_zero (by decide)) hx
    exact h.no_torsion_of_no_solutions (by decide : 0 < 3)
      (fun _ ha => ha.odd_small_zero (by decide) (by decide)) ht
  · exact h.no_torsion_of_no_solutions (by decide : 0 < 7)
      (fun _ ha => ha.odd_small_zero (by decide) (by decide)) hx

theorem minimal (hn : ¬Subsingleton (TorCok C)) : 8 ≤ r :=
  Nat.le_of_not_gt fun hr => hn (h.below_eight hr)

omit h in
theorem nine_zero (h : Prefix 9 D C) : Subsingleton (TorCok C) := by
  apply subsingleton_of_zero
  intro x
  have hx := h.annihilate x
  rw [show 9 = 3 * 3 by decide, mul_nsmul] at hx
  have h3 {y : TorCok C} (hy : (3 : ℕ) • y = 0) : y = 0 :=
    h.no_torsion_of_no_solutions (by decide) (fun _ ha => ha.nine_zero) hy
  exact h3 (h3 hx)

omit h in
theorem eleven_zero (h : Prefix 11 D C) : Subsingleton (TorCok C) :=
  subsingleton_of_zero fun x =>
    h.no_torsion_of_no_solutions (by decide) (fun _ ha => ha.eleven_zero) (h.annihilate x)

omit h in
theorem eight_twice (h : Prefix 8 D C) (x : TorCok C) : (2 : ℕ) • x = 0 := by
  have h4 {y : TorCok C} (hy : (4 : ℕ) • y = 0) : (2 : ℕ) • y = 0 :=
    (h.solutionOf_mul (by decide) y hy).mp (h.solutionOf_valid (by decide) y hy).eight_four
  have hx := h.annihilate x
  rw [show 8 = 2 * 4 by decide, mul_nsmul] at hx
  have hx' := h4 hx
  rw [← mul_nsmul] at hx'
  exact h4 hx'

omit h in
theorem ten_twice (h : Prefix 10 D C) (x : TorCok C) : (2 : ℕ) • x = 0 := by
  have hx := h.annihilate x
  rw [show 10 = 2 * 5 by decide, mul_nsmul] at hx
  exact h.no_torsion_of_no_solutions (by decide) (fun _ ha => ha.ten_odd_zero) hx

theorem below_twelve_parameters (hr : r < 12) (hn : ¬Subsingleton (TorCok C)) :
    r = 8 ∨ r = 10 := by
  have hh := h.minimal hn
  have h9 : r ≠ 9 := by rintro rfl; exact hn h.nine_zero
  have h11 : r ≠ 11 := by rintro rfl; exact hn h.eleven_zero
  omega

theorem below_twelve_twice (hr : r < 12) (x : TorCok C) : (2 : ℕ) • x = 0 := by
  by_cases ht : Subsingleton (TorCok C)
  · exact Subsingleton.elim _ _
  rcases h.below_twelve_parameters hr ht with rfl | rfl
  · exact h.eight_twice x
  · exact h.ten_twice x

theorem below_twelve_binary (hr : r < 12) (hn : ¬Subsingleton (TorCok C)) :
    Nonempty (TorCok C ≃+ ZMod 2) :=
  h.binary_group (h.below_twelve_twice hr)
    (fun _ _ ha hb => ha.binary_unique hb (h.below_twelve_parameters hr hn)) hn

/-- Even a single nonzero element annihilated by an odd number needs parameter twelve. -/
theorem odd_minimal {m : ℕ} (hm : Odd m) {x : TorCok C} (hx : x ≠ 0)
    (hmx : m • x = 0) : 12 ≤ r := by
  by_contra! hr
  obtain ⟨k, rfl⟩ := hm
  rw [add_smul, mul_nsmul, h.below_twelve_twice hr, smul_zero, one_smul, zero_add] at hmx
  exact hx hmx

end Prefix

variable {r : ℕ} {p : ℕ → ℕ} {X : Type*} [PartialOrder X] (o : Ordinary r p X)

theorem ordinary_minimal (hn : ¬Subsingleton (TorCok (upZ o 2))) : 8 ≤ r :=
  (ordinary_prefix o).minimal hn

theorem ordinary_odd_minimal {m : ℕ} (hm : Odd m) {x : TorCok (upZ o 2)}
    (hx : x ≠ 0) (hmx : m • x = 0) : 12 ≤ r :=
  (ordinary_prefix o).odd_minimal hm hx hmx

theorem ordinary_below_twelve (hr : r < 12) (hn : ¬Subsingleton (TorCok (upZ o 2))) :
    (r = 8 ∨ r = 10) ∧ Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) :=
  ⟨(ordinary_prefix o).below_twelve_parameters hr hn, (ordinary_prefix o).below_twelve_binary hr hn⟩

end
end TorsionRealization
