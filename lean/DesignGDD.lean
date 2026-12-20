import DesignGDDMaster
import Mathlib.Tactic.Linarith

/-!
# A uniform divisibility condition for group-divisible designs

A bounded initial segment of group counts is supplied by the fixed-group
construction. Any larger count admits a truncated transversal master
whose column sizes are smaller than the target. Strong induction thus
keeps the group size fixed while allowing arbitrarily many groups.
-/

noncomputable section
namespace TorsionRealization.Design
open Finset
open scoped Classical

namespace GDD

theorem split_count {d r m : ℕ} (hd : 3 ≤ d) (hr : 0 < r)
    (hm : 2*d*((d+1)*r) ≤ m) :
    ∃ s b, r ∣ s ∧ d ≤ b ∧ b ≤ s ∧ s < m ∧ m = d*s+b := by
  let L := (d+1)*r
  let t := m/L
  let s := r*(t+1)
  have hl : 0 < L := Nat.mul_pos (Nat.succ_pos _) hr
  have ht : 2*d ≤ t := (Nat.le_div_iff_mul_le hl).mpr hm
  have hr₁ : 2*d*r ≤ t*r := Nat.mul_le_mul_right r ht
  have hr₂ : d ≤ d*r := Nat.le_mul_of_pos_right _ hr
  have hlow : (d+1)*r*t ≤ m := Nat.mul_div_le _ _
  have hhigh : m < (d+1)*r*(t+1) := by
    have h := Nat.mod_lt m hl
    have he : L*t + m%L = m := Nat.div_add_mod _ _
    change m < L*(t+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hlo : d*s + d ≤ m := by
    unfold s
    nlinarith only [hr₁,hr₂,hlow]
  have hhi : m ≤ d*s + s := by
    unfold s
    nlinarith only [hhigh]
  have hsm : s < m := by
    have := Nat.le_mul_of_pos_left s (by omega : 0 < d)
    omega
  exact ⟨s,m-d*s,dvd_mul_right _ _,by omega,by omega,hsm,by omega⟩

theorem initial_segment (d N : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℕ, 0 < M ∧ ∀ m g : ℕ, d ≤ m → m ≤ N → 0 < g → M ∣ g → Uniform d m g := by
  choose f hp hf using fun i : ℕ => fixed_groups (by omega : 2 ≤ d) (Nat.le_add_right d i)
  refine ⟨∏ i ∈ range (N+1), f i,prod_pos (fun i _ => hp i),?_⟩
  intro m g hm hN hg hM
  have hdv : f (m-d) ∣ g := dvd_trans (dvd_prod_of_mem f
    (mem_range.mpr (by omega : m-d < N+1))) hM
  simpa only [Nat.add_sub_of_le hm] using hf (m-d) g hg hdv

end GDD

/-- Uniform `d`-GDDs of type `g^m` for all `m ≥ d` and every positive
multiple `g` of one fixed number depending only on `d`. -/
theorem gdd (d : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℕ, 0 < M ∧ ∀ m g : ℕ, d ≤ m → 0 < g → M ∣ g →
      Has d (fun x y : Fin m × Fin g => x.1 ≠ y.1) := by
  let r := GDD.factor (d+1)
  let N := 2*d*((d+1)*r) + d + 1
  obtain ⟨M,hM,h⟩ := GDD.initial_segment d N hd
  refine ⟨M,hM,?_⟩
  intro m g hm hg hdv
  change GDD.Uniform d m g
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hle : m ≤ N
    · exact h m g hm hle hg hdv
    obtain ⟨s,b,hs,hb,hbs,hsm,he⟩ := GDD.split_count hd (GDD.factor_pos (d+1))
      (by unfold N r at hle; omega : 2*d*((d+1)*GDD.factor (d+1)) ≤ m)
    have h₁ := h d g le_rfl (by unfold N; omega) hg hdv
    have h₂ := h (d+1) g (Nat.le_succ _) (by unfold N; omega) hg hdv
    have h₃ := ih s hsm (hb.trans hbs)
    have h₄ := ih b (hbs.trans_lt hsm) hb
    rw [he]
    exact GDD.combine (by omega) hs hbs h₁ h₂ h₃ h₄

end TorsionRealization.Design
