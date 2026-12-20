import DesignAdmissible
import DesignSix

/-!
# Every sufficiently large admissible size in §4

One unit consists of 6d(d−1) cells. We compute the sum of the missing
degrees in each sign, so one unit satisfies both divisibility tests.
On the negative side a second spare point restores the rows.
-/
namespace TorsionRealization.Design
open Finset Residue Six
open scoped Classical
noncomputable section
variable {d : ℕ}

namespace Six
lemma pos_size (d : ℕ) : Fintype.card (Pos d) = 3 * (2*d*(d-1)) := by
  simp only [Pos,Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

lemma unit_size (d : ℕ) : Fintype.card (Patch d) = 3 * (2*d*(d-1)) := by
  rw [patch_size,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

lemma pos_sum (hd : 3 ≤ d) : ∑ a, hits (islands d a) = 4*d*(d-1) * (3*(d-1)) := by
  simp_rw [islands_count hd]
  rw [Fintype.sum_sum_type]
  simp only [island_count,sum_const_zero,zero_add,sum_const,card_univ,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,smul_eq_mul]
  ring

lemma neg_sum (hd : 3 ≤ d) : ∑ a, hits (gaps d a) = 10*d*(d-1)*(d-1) := by
  simp_rw [gaps_count hd]
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [gap_count,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,smul_eq_mul]
  ring

lemma pos_good (hd : 3 ≤ d) : Admissible d (islands d) := by
  refine ⟨islands_sep,islands_sym,islands_degree hd,?_⟩
  rw [pos_sum hd]
  exact ⟨4 * (3*(d-1)),by ring⟩

lemma neg_good (hd : 3 ≤ d) : Admissible d (gaps d) := by
  refine ⟨fun _ _ k => k.1,cross_sym _,gaps_degree hd,?_⟩
  rw [neg_sum hd]
  exact ⟨10 * (d-1),by ring⟩
end Six

theorem six_all_large (d : ℕ) (hd : 3 ≤ d) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → 2*d*(d-1) ∣ x → SixInput d x := by
  have h : 0 < 3 * (2*d*(d-1)) := by
    have : 0 < d-1 := by omega
    positivity
  have dv : d*(d-1) ∣ 3*(2*d*(d-1)) := ⟨6,by ring⟩
  obtain ⟨a,plain⟩ := all_large_copies (I := Pos d) hd (by rw [pos_size]; exact h)
    (by rw [pos_size]; exact dv) none_admissible
  obtain ⟨b,pos⟩ := all_large_copies hd (by rw [pos_size]; exact h)
    (by rw [pos_size]; exact dv) (pos_good hd)
  obtain ⟨c,neg⟩ := all_large_copies hd (by rw [unit_size]; exact h)
    (by rw [unit_size]; exact dv) (neg_good hd)
  refine ⟨a+b+c,?_⟩
  intro x hx k
  have e := Nat.mul_dvd_mul_left 3 k
  have hp : Fintype.card (Pos d) ∣ 3*x := by rwa [pos_size]
  have hn : Fintype.card (Patch d) ∣ 3*x := by rwa [unit_size]
  exact ⟨complete_of_none (plain _ (by omega) hp),positive (pos _ (by omega) hp),
    minus hd (neg _ (by omega) hn)⟩

end
end TorsionRealization.Design
