import BlocksAssembly

/-! # Counting the completed upper rank by local replications -/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section

namespace Layout
variable {r : ℕ} {P V : Type} [Fintype P] [Fintype V] {S : Stars r P V} (L : Layout S)

lemma degree_total (S : Stars r P V) : ∑ v, S.deg v = r*(r+1) := by
  simp only [Stars.deg,hits]
  rw [sum_comm]
  have h (p : P) : (∑ v : V, @ite ℕ (v ∈ S.star p) (Classical.propDecidable _) 1 0) =
      r+1 := (hits.member _).trans (S.size p)
  simp_rw [h]
  rw [sum_const,card_univ,S.points,smul_eq_mul]

lemma count_top :
    Fintype.card L.Top + (∑ p, ∑ v, reps (L.family p) v) =
    (∑ p, (L.family p).card) + Fintype.card V * r + r*(r+1) := by
  have he (v : V) : L.extra v + ∑ p, reps (L.family p) v = r + S.deg v :=
    Nat.sub_add_cancel (L.capacity v)
  simp only [Top,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe,Fintype.card_fin]
  rw [sum_comm,add_assoc,← sum_add_distrib,sum_congr rfl (fun v _ => he v),
    sum_add_distrib,sum_const,card_univ,smul_eq_mul,degree_total,add_assoc]

lemma star_reps (p : P) :
    (∑ v, reps (L.family p) v) = ∑ v ∈ S.star p, reps (L.family p) v :=
  (sum_subset (subset_univ _) (fun _ _ hv => (L.partitions p).off hv)).symm

end Layout

end
end TorsionRealization
