import BlocksSums
import WiringCommon

/-!
# Counting incidences with weights

Every active core edge has two ends. The cross edges have only one
core end, for which the later count must be corrected.
-/
namespace TorsionRealization.Wiring
open Finset Graph Round
open scoped Classical
noncomputable section
variable {P A U S : Type} [Fintype P] [Fintype A] [Fintype S] [Fintype U]

lemma across (κ : U → S) (g : Vtx κ P → ℤ)
    (ht : ∀ p, g (.inl (tip p)) = 0) (hl : ∀ p, g (.inl (edge p p)) = 0)
    (he : ∀ x, g (.inr (.inr (.inr x))) = 0) :
    2 * (∑ v, g v) =
      (∑ p, ∑ v ∈ star κ (.inl p), g v) +
      (∑ u, ∑ p, g (.inr (.inl (p,u)))) + 2 * ∑ s, g (.inr (.inr (.inl s))) := by
  rw [Fintype.sum_sum_type g, Fintype.sum_sum_type (fun z => g (.inr z)),
    Fintype.sum_sum_type (fun z => g (.inr (.inr z))),Fintype.sum_prod_type]
  simp only [he,sum_const_zero,sum_left]
  rw [sum_add_distrib, both_ends (fun l => g (.inl l)) ht hl,
    sum_comm (f := fun u p => g (.inr (.inl (p,u))))]
  ring

omit [Fintype A] in
lemma by_pair [AddCommGroup A] (Q : Requests A S) (F : S → ℤ) :
    (∑ u, F (group Q u).1) = 2 * ∑ s, (pairs Q s : ℤ) * F s := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,group,← two_mul]
  rw [Fintype.sum_sigma]
  simp
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end TorsionRealization.Wiring
