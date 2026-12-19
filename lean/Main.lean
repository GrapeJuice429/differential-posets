import Incidence
import Factorization

/-!
# Rank differences of differential posets

A n is the cover matrix from rank n to rank n+1. The hypotheses are a
singleton bottom, entries zero or one, and the differential commutator in
each rank. Every conclusion concerns the rank sizes alone.
-/

namespace Differential

variable {r : ℕ} {p : ℕ → ℕ} (hr : 0 < r) (hp : p 0 = 1)
  (A : ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ)
  (h01 : ∀ n i j, A n i j = 0 ∨ A n i j = 1)
  (h0 : ∀ i j, (∑ w, A 0 w i * A 0 w j) = if i = j then (r : ℚ) else 0)
  (hS : ∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
    (∑ v, A n i v * A n j v) + if i = j then (r : ℚ) else 0)

include hr hp h01 h0 hS

/-- A common lower bound through the full range of orders k ≤ r. -/
theorem rank_bound {k n : ℕ} (hk : k ≤ r) (hn : 2 ≤ n) :
    ((n:ℚ)-1)/4 ≤ iterDiff k (fun m => (p m:ℚ)) n := by
  obtain ⟨q, hq0, hq, hfac⟩ := factorization hr (Incidence.system A h01 h0 hS hp)
  change (fun m => Incidence.pair p m (Incidence.ones p m) (Incidence.ones p m)) =
    conv (kern r) q at hfac
  simp_rw [Incidence.norm_ones] at hfac
  rw [hfac]
  exact positive_diffs hr hk q hq0 hq hn

/-- In particular the r-th differences are positive from rank two on. -/
theorem positive_rank_diffs {k n : ℕ} (hk : k ≤ r) (hn : 2 ≤ n) :
    0 < iterDiff k (fun m => (p m:ℚ)) n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  exact lt_of_lt_of_le (by linarith only [hn']) (rank_bound hr hp A h01 h0 hS hk hn)

/-- Every prescribed natural bound is exceeded by all sufficiently late gaps. -/
theorem rank_gaps_grow (b : ℕ) : ∀ n : ℕ, 4*b+1 ≤ n → p n + b < p (n+1) := by
  intro n hn
  have h := rank_bound hr hp A h01 h0 hS (k := 1) (n := n+1) hr (by omega)
  change (((n+1:ℕ):ℚ)-1)/4 ≤ (p (n+1):ℚ) - p n at h
  have hn' : 4*(b:ℚ)+1 ≤ n := by exact_mod_cast hn
  push_cast at h
  have h' : (p n:ℚ) + b < (p (n+1):ℚ) := by linarith only [h, hn']
  exact_mod_cast h'

/-- For r ≥ 2 the consecutive rank gaps are strictly increasing. -/
theorem strict_gap_growth (h2 : 2 ≤ r) (n : ℕ) :
    p (n+1) + p (n+1) < p (n+2) + p n := by
  have h := positive_rank_diffs hr hp A h01 h0 hS h2 (n := n+2) (by omega)
  change 0 < ((p (n+2):ℚ) - p (n+1)) - ((p (n+1):ℚ) - p n) at h
  have h' : (p (n+1):ℚ) + p (n+1) < (p (n+2):ℚ) + p n := by linarith only [h]
  exact_mod_cast h'

end Differential
