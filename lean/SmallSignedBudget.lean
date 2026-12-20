import SmallTripleScore

/-!
# The signed budget (15)

Fix an opposite pair of labels with nonzero binary projection. Counting
the weighted contacts from just this sign class produces (15). For
labels modulo four the class comprises every binary-active line.
-/

namespace TorsionRealization.Small
noncomputable section
open Finset
open scoped Classical

variable {A : Type*} [AddCommGroup A] {V : Type} [Fintype V]

structure OddDirection (F : A →+ ZMod 2) (x : A) : Prop where
  proj : F x ≠ 0
  neg : x ≠ -x

def signLines (a : V → A) (x : A) := (active a).filter fun e => a e = x ∨ a e = -x

@[simp] theorem mem_signLines {a : V → A} {x : A} {e : V} :
    e ∈ signLines a x ↔ a e ≠ 0 ∧ (a e = x ∨ a e = -x) :=
  mem_filter.trans (and_congr_left' mem_active)

namespace OddDirection
variable {F : A →+ ZMod 2} {x y : A}

theorem project_ne (h : OddDirection F x) (hy : y = x ∨ y = -x) : F y ≠ 0 := by
  rcases hy with rfl | rfl
  · exact h.proj
  · rw [map_neg, neg_ne_zero]
    exact h.proj

theorem sign_ne (h : OddDirection F x) (hy : y = x ∨ y = -x) : y ≠ -y := by
  rcases hy with rfl | rfl
  · exact h.neg
  · rw [neg_neg]
    exact h.neg.symm

end OddDirection

namespace Diagram
variable {P B : Type} [Fintype P] [Fintype B] (D : Diagram 12 P V B)

def penalty (F : A →+ ZMod 2) (a : V → A) (x : A) (i : P) : ℤ :=
  2 * (D.mass a i x : ℤ) * (11 - D.valence a i) +
    ((D.valence (F ∘ a) i : ℤ) - D.mass a i x) * D.mass a i x +
    ((D.count a i x : ℤ) - D.count a i (-x)) ^ 2

/-- At a line of size at least four, a point carrying just one line of the
sign class has one extra unit of unused point capacity. -/
def ExtraSpace (a : V → A) (x : A) : Prop :=
  ∀ e ∈ signLines a x, 4 ≤ (D.line e).card →
    ∀ i ∈ D.line e, D.mass a i x = 1 → D.valence a i + (D.line e).card ≤ 12

variable {F : A →+ ZMod 2} {a : V → A} {x : A} {e : V} {i : P}

theorem mem_signed_iff : e ∈ D.signed a i x ↔ i ∈ D.line e ∧ e ∈ signLines a x := by
  simp [and_assoc]

theorem signed_sub (a : V → A) (x : A) (i : P) : D.signed a i x ⊆ D.live a i :=
  fun _ he => (D.mem_signed.mp he).1

theorem signed_project (h : OddDirection F x) (a : V → A) (i : P) :
    D.signed a i x ⊆ D.live (F ∘ a) i := by
  intro e he
  obtain ⟨he', hs⟩ := D.mem_signed.mp he
  exact D.mem_live.mpr ⟨(D.mem_live.mp he').1, h.project_ne hs⟩

theorem mass_project (h : OddDirection F x) (a : V → A) (i : P) :
    D.mass a i x ≤ D.valence (F ∘ a) i :=
  (D.signed_card h.neg a i).symm.trans_le (card_le_card (D.signed_project h a i))

theorem signed_exchange {M : Type*} [AddCommMonoid M] (a : V → A) (x : A)
    (w : P → V → M) :
    ∑ i, ∑ e ∈ D.signed a i x, w i e =
      ∑ e ∈ signLines a x, ∑ i ∈ D.line e, w i e := by
  unfold signed signLines
  simp_rw [sum_filter]
  rw [D.live_sum a (fun i e => if a e = x ∨ a e = -x then w i e else 0)]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

theorem signed_incidence (hx : x ≠ -x) (a : V → A) :
    ∑ i, (D.mass a i x : ℤ) = ∑ e ∈ signLines a x, ((D.line e).card : ℤ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, D.signed_card hx] using
    D.signed_exchange a x (fun _ _ => (1 : ℤ))

theorem penalty_eq (F : A →+ ZMod 2) (hx : x ≠ -x) (a : V → A) (i : P) :
    D.penalty F a x i = 22 * (D.mass a i x : ℤ) -
      ∑ e ∈ D.signed a i x, D.score3 F a e i := by
  unfold score3
  rw [D.signed_sum hx a i (fun y => 2 * (D.valence a i : ℤ) - D.valence (F ∘ a) i +
    2 * D.count a i (-y))]
  unfold penalty mass
  simp only [nsmul_eq_mul, neg_neg, Nat.cast_add]
  ring

variable {D}

theorem Solution.penalty_nonneg (ha : D.Solution a) (h : OddDirection F x) (i : P) :
    0 ≤ D.penalty F a x i := by
  have ht : D.valence a i ≤ 11 := ha.valence_bound i
  have hs := D.mass_project h a i
  unfold penalty
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (by omega))
    (mul_nonneg (by omega) (by positivity))) (sq_nonneg _)

/-- Inequality (15), including its order-four specialization. -/
theorem Solution.penalty_sum (ha : D.Solution a) (h : OddDirection F x) :
    ∑ i, D.penalty F a x i ≤ ∑ e ∈ signLines a x, 18 * (((D.line e).card : ℤ) - 2) := by
  simp_rw [D.penalty_eq F h.neg]
  rw [sum_sub_distrib, ← mul_sum, D.signed_incidence h.neg,
    D.signed_exchange a x (fun i e => D.score3 F a e i), mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro e he
  have hs := (mem_signLines.mp he).2
  have := ha.score3_lower (h.project_ne hs) (h.sign_ne hs)
  omega

end Diagram
end
end TorsionRealization.Small
