import TowerBounded
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Instances.Rat

/-!
# The colored partition generating series

A geometric factor enlarges one color's width bound by one. Iterating
over all colors and lengths gives the bounded product. Arbitrary finite
products containing the first n terms have the same coefficient at n,
which also proves convergence of the unordered infinite product.
-/

noncomputable section
namespace Critical.Young
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology Classical
variable {c : ℕ}

def boundedSeries (h : Fin c → ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => count h n

def geometric (k : ℕ) : PowerSeries ℚ := (1 - X ^ (k+1) : PowerSeries ℚ)⁻¹

theorem denominator (k : ℕ) : constantCoeff (1 - X ^ (k+1) : PowerSeries ℚ) ≠ 0 := by
  simp

theorem series_widen (h : Fin c → ℕ) (j : Fin c) :
    boundedSeries (widen h j) = boundedSeries h * geometric (h j) := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (denominator _)).mpr
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow']
  simp only [boundedSeries,coeff_mk]
  rw [count_widen h j n]
  split <;> simp

theorem bounded_formula (h : Fin c → ℕ) :
    boundedSeries h = ∏ j, ∏ k ∈ range (h j), geometric k := by
  induction h using (measure (fun u : Fin c → ℕ => ∑ j, u j)).wf.induction with
  | h h ih =>
    by_cases hz : ∀ j, h j = 0
    · rw [show h = (fun _ => 0) from funext hz]
      simp only [range_zero,prod_empty,prod_const_one]
      apply PowerSeries.ext
      intro n
      simp [boundedSeries,count_zero,coeff_one]
    push_neg at hz
    obtain ⟨j,hj⟩ := hz
    let u := Function.update h j (h j-1)
    have hu : u j = h j-1 := Function.update_self _ _ _
    have ho (l) (hl : l ≠ j) : u l = h l := Function.update_of_ne hl _ _
    have he : widen u j = h := by
      funext l
      by_cases hl : l = j
      · rw [hl,widen_self,hu,Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
      rw [widen_other _ _ hl,ho l hl]
    have hl : ∑ l, u l < ∑ l, h l := by
      rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ h (mem_univ j),hu]
      have hs : ∑ l ∈ univ.erase j, u l = ∑ l ∈ univ.erase j, h l :=
        sum_congr rfl fun l h => ho _ (mem_erase.mp h).1
      rw [hs]
      omega
    rw [← he,series_widen,ih u hl,
      ← prod_erase_mul _ (fun l => ∏ k ∈ range (u l), geometric k) (mem_univ j),
      ← prod_erase_mul _ (fun l => ∏ k ∈ range (widen u j l), geometric k) (mem_univ j),
      widen_self,prod_range_succ,mul_assoc]
    congr 1
    exact prod_congr rfl fun l h => by rw [widen_other _ _ (mem_erase.mp h).1]

theorem coeff_finite (c m n : ℕ) (h : n ≤ m) :
    coeff n (∏ k ∈ range m, geometric k ^ c) = (ranks c n : ℚ) := by
  have hc := bounded_formula (fun _ : Fin c => m)
  rw [prod_const,card_univ,Fintype.card_fin] at hc
  rw [prod_pow,← hc,boundedSeries,coeff_mk,count_stable _ (fun _ => h)]

theorem coeff_large (f : PowerSeries ℚ) {k n : ℕ} (h : n ≤ k) :
    coeff n (f * geometric k) = coeff n f := by
  have he : (f * geometric k) * (1 - X ^ (k+1)) = f := by
    rw [geometric,mul_assoc,PowerSeries.inv_mul_cancel _ (denominator k),mul_one]
  have hh := congrArg (coeff n) he
  rwa [mul_sub,mul_one,map_sub,coeff_mul_X_pow',if_neg (by omega),sub_zero] at hh

theorem coeff_large_pow (f : PowerSeries ℚ) {k n : ℕ} (h : n ≤ k) (c : ℕ) :
    coeff n (f * geometric k ^ c) = coeff n f := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ,← mul_assoc,coeff_large _ h,ih]

theorem coeff_stable (c n : ℕ) (s : Finset ℕ) (hs : range n ⊆ s) :
    coeff n (∏ k ∈ s, geometric k ^ c) = (ranks c n : ℚ) := by
  rw [← prod_sdiff hs,mul_comm]
  have ht : ∀ t : Finset ℕ, (∀ k ∈ t, n ≤ k) →
      coeff n ((∏ k ∈ range n, geometric k ^ c) * ∏ k ∈ t, geometric k ^ c) = (ranks c n : ℚ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro; rw [prod_empty,mul_one,coeff_finite _ _ _ le_rfl]
    | insert k s hk ih =>
      intro h
      rw [prod_insert hk,mul_comm (geometric k ^ c),← mul_assoc,
        coeff_large_pow _ (h k (mem_insert_self _ _))]
      exact ih fun _ hl => h _ (mem_insert_of_mem hl)
  apply ht
  exact fun k hk => le_of_not_gt fun h => (mem_sdiff.mp hk).2 (mem_range.mpr h)

theorem hasProd_ranks (c : ℕ) :
    HasProd (fun k : ℕ => geometric k ^ c)
      (PowerSeries.mk (fun n => (ranks c n : ℚ))) := by
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℚ _ _ _).mpr
  intro n
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (range n)] with s hs
  rw [coeff_mk]
  exact coeff_stable _ _ _ hs

/-- The rank sequence in the paper, with the product indexed from k+1. -/
theorem ranks_generating_function (c n : ℕ) :
    coeff n (∏' k : ℕ, ((1 - X ^ (k+1) : PowerSeries ℚ)⁻¹)^c) = (ranks c n : ℚ) := by
  change coeff n (∏' k : ℕ, geometric k ^ c) = _
  rw [(hasProd_ranks c).tprod_eq,coeff_mk]

end Critical.Young
