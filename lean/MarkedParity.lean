import SmallAnnihilation
import SmallOrdinary

/-!
# The parity obstruction with lines of size at most two

The identity holds for any group-valued labeling killed by the block
rows. It applies in particular to the actual transpose cokernel of the
second up map. Every integral lift of a cyclic coordinate of order
divisible by four gives an even diagonal numerator in equation (7).
-/
namespace TorsionRealization
open Finset Matrix Small
open scoped Classical
noncomputable section

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {D : Diagram r P V B} {A : Type*} [AddCommGroup A] {a : V → A}

theorem Small.Diagram.Solution.twice_sum (ha : D.Solution a)
    (short : ∀ v, (D.line v).card ≤ 2) : (2 : ℕ) • ∑ v, a v = 0 := by
  calc
    _ = ∑ v, (D.line v).card • a v := by
      rw [smul_sum]
      refine sum_congr rfl (fun v _ => ?_)
      by_cases hz : a v = 0
      · simp [hz]
      rw [le_antisymm (short _) (ha.line_size hz)]
    _ = ∑ p, ∑ v ∈ D.star p, a v := (sum_fibers univ D.star a).symm
    _ = 0 := sum_eq_zero (fun _ _ => ha.star_zero _)

theorem Small.Diagram.Solution.even_lift (ha : D.Solution a)
    (short : ∀ v, (D.line v).card ≤ 2) {d : ℕ} (hd : 4 ∣ d)
    (f : A →+ ZMod d) (w : V → ℤ) (hw : ∀ v, (w v : ZMod d) = f (a v)) :
    Even (∑ v, w v) ∧ Even (∑ v, w v * w v) := by
  have e : ((2 * ∑ v, w v : ℤ) : ZMod d) = 0 := by
    rw [Int.cast_mul,Int.cast_ofNat,Int.cast_sum]
    simp_rw [hw]
    rw [← map_sum,two_mul,← two_nsmul,← map_nsmul,ha.twice_sum short,map_zero]
  have div : (4:ℤ) ∣ 2 * ∑ v, w v :=
    dvd_trans (by exact_mod_cast hd) (ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mp e)
  have h : (2:ℤ) ∣ ∑ v, w v := by omega
  refine ⟨even_iff_two_dvd.mpr h,even_iff_two_dvd.mpr ?_⟩
  have h' : (2:ℤ) ∣ (∑ v, w v * w v) - ∑ v, w v := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun v _ => ?_
    rw [← mul_sub_one]
    exact even_iff_two_dvd.mp (Int.even_mul_pred_self _)
  exact (dvd_sub_left h).mp h'

/-- In an arbitrary ordinary differential poset this uses the same
labels and choice of coordinate lift as the Gram formula. -/
theorem ordinary_parity {p : ℕ → ℕ} {X : Type*} [PartialOrder X]
    (o : Differential.Ordinary r p X)
    (short : ∀ v, ((ofPrefix (ordinary_prefix o)).line v).card ≤ 2)
    {d : ℕ} (hd : 4 ∣ d) (f : Cok (upZ o 2)ᵀ →+ ZMod d)
    (w : Fin (p 2) → ℤ) (hw : ∀ v, (w v : ZMod d) = f (cls (upZ o 2) v)) :
    (2 : ℕ) • (∑ v, cls (upZ o 2) v) = 0 ∧
    Even (∑ v, w v) ∧ Even (∑ v, w v * w v) := by
  have h := canonical_solution (ordinary_prefix o)
  exact ⟨h.twice_sum short,h.even_lift short hd f w hw⟩

end
end TorsionRealization
