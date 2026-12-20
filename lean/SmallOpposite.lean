import SmallGlobal

/-!
# Upper bounds on the ordered opposite count

The two orientations of a sign class of multiplicity `m` contribute at
most `m^2/2`. Summing by the labels themselves avoids choosing an orientation
for each class. We keep a separate bound for a large distinguished class.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

def mass (a : V → A) (i : P) (x : A) := D.count a i x + D.count a i (-x)

def signed (a : V → A) (i : P) (x : A) :=
  (D.live a i).filter fun e => a e = x ∨ a e = -x

def apart (a : V → A) (i : P) (x : A) :=
  (D.live a i).filter fun e => ¬(a e = x ∨ a e = -x)

variable {a : V → A} {i : P} {x y : A}

@[simp] theorem mem_signed {e : V} :
    e ∈ D.signed a i x ↔ e ∈ D.live a i ∧ (a e = x ∨ a e = -x) := mem_filter

@[simp] theorem mem_apart {e : V} :
    e ∈ D.apart a i x ↔ e ∈ D.live a i ∧ ¬(a e = x ∨ a e = -x) := mem_filter

@[simp] theorem mass_neg (a : V → A) (i : P) (x : A) :
    D.mass a i (-x) = D.mass a i x := by simp [mass, add_comm]

theorem signed_union (hx : x ≠ -x) (a : V → A) (i : P) :
    D.signed a i x = ((D.live a i).filter fun e => a e = x) ∪
      ((D.live a i).filter fun e => a e = -x) ∧
    Disjoint ((D.live a i).filter fun e => a e = x) ((D.live a i).filter fun e => a e = -x) := by
  constructor
  · ext e
    simp only [mem_signed, mem_union, mem_filter, and_or_left]
  · exact disjoint_filter.mpr fun _ _ h h' => hx (h.symm.trans h')

theorem signed_card (hx : x ≠ -x) (a : V → A) (i : P) :
    (D.signed a i x).card = D.mass a i x := by
  obtain ⟨h, hd⟩ := D.signed_union hx a i
  rw [h, card_union_of_disjoint hd]
  rfl

theorem apart_card (hx : x ≠ -x) (a : V → A) (i : P) :
    D.mass a i x + (D.apart a i x).card = D.valence a i := by
  rw [← D.signed_card hx]
  exact card_filter_partition (D.live a i) (fun e => a e = x ∨ a e = -x)

theorem mass_le (hx : x ≠ -x) (a : V → A) (i : P) :
    D.mass a i x ≤ D.valence a i :=
  (Nat.le_add_right _ _).trans_eq (D.apart_card hx a i)

theorem mass_full (hx : x ≠ -x) (hm : D.mass a i x = D.valence a i) :
    ∀ e ∈ D.live a i, a e = x ∨ a e = -x := by
  have he : D.signed a i x = D.live a i :=
    eq_of_subset_of_card_le (filter_subset _ _) ((D.signed_card hx a i).trans hm).symm.le
  exact fun e h => (D.mem_signed.mp (he.symm ▸ h)).2

theorem mass_other (hy : y ≠ -y) (hne : ¬(y = x ∨ y = -x)) (a : V → A) (i : P) :
    D.mass a i y ≤ (D.apart a i x).card := by
  rw [← D.signed_card hy]
  apply card_le_card
  intro e he
  obtain ⟨h, he'⟩ := D.mem_signed.mp he
  refine D.mem_apart.mpr ⟨h, ?_⟩
  rcases he' with h' | h'
  · rwa [h']
  · rw [h']
    rintro (h'' | h'')
    · exact hne (.inr (neg_eq_iff_eq_neg.mp h''))
    · exact hne (.inl (neg_injective h''))

theorem signed_sum {M : Type*} [AddCommMonoid M] (hx : x ≠ -x) (a : V → A)
    (i : P) (f : A → M) :
    ∑ e ∈ D.signed a i x, f (a e) =
      D.count a i x • f x + D.count a i (-x) • f (-x) := by
  obtain ⟨h, hd⟩ := D.signed_union hx a i
  rw [h, sum_union hd]
  exact congrArg₂ (· + ·)
    (sum_eq_card_nsmul fun _ he => congrArg f (mem_filter.mp he).2)
    (sum_eq_card_nsmul fun _ he => congrArg f (mem_filter.mp he).2)

theorem split_sum {M : Type*} [AddCommMonoid M] (hx : x ≠ -x) (a : V → A)
    (i : P) (f : A → M) :
    ∑ e ∈ D.live a i, f (a e) = D.count a i x • f x + D.count a i (-x) • f (-x) +
      ∑ e ∈ D.apart a i x, f (a e) := by
  rw [← D.signed_sum hx a i f]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem opposite_split (hx : x ≠ -x) (a : V → A) (i : P) :
    D.opposite a i = 2 * D.count a i x * D.count a i (-x) +
      ∑ e ∈ D.apart a i x, D.count a i (-a e) := by
  unfold opposite
  rw [D.split_sum hx a i (fun y => D.count a i (-y))]
  simp only [nsmul_eq_mul, Nat.cast_id, neg_neg]
  ring

theorem opposite_fibers [Fintype A] (a : V → A) (i : P) (f : A → ℕ) :
    ∑ e ∈ D.live a i, f (a e) = ∑ x, D.count a i x * f x := by
  rw [← sum_fiberwise (D.live a i) a (fun e => f (a e))]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_card_nsmul (b := f x) (fun _ he => congrArg f (mem_filter.mp he).2),
    nsmul_eq_mul, Nat.cast_id]
  rfl

theorem opposite_mass [Fintype A] (a : V → A) (i : P) :
    2 * D.opposite a i ≤ ∑ e ∈ D.live a i, D.mass a i (a e) := by
  let c := D.count a i
  have h : 2 * (∑ x, c x * c (-x)) ≤ ∑ x, (c x * c x + c (-x) * c (-x)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    nlinarith [sq_nonneg ((c x : ℤ) - c (-x))]
  have hn : ∑ x, c (-x) * c (-x) = ∑ x, c x * c x :=
    Equiv.sum_comp (Equiv.neg A) (fun x => c x * c x)
  rw [sum_add_distrib, hn] at h
  unfold opposite mass
  rw [sum_add_distrib, D.opposite_fibers a i (fun x => D.count a i (-x)),
    D.opposite_fibers a i (D.count a i)]
  dsimp [c] at h
  omega

/-- The bound when no class exceeds the given multiplicity. -/
theorem opposite_bound [Fintype A] {m : ℕ}
    (hm : ∀ e ∈ D.live a i, D.mass a i (a e) ≤ m) :
    2 * D.opposite a i ≤ D.valence a i * m :=
  (D.opposite_mass a i).trans (by
    simpa [valence] using sum_le_card_nsmul (D.live a i) (fun e => D.mass a i (a e)) m hm)

/-- The quadratic bound, in particular for scalar or vector ternary labels. -/
theorem opposite_square [Fintype A] (hneg : ∀ x : A, x ≠ 0 → x ≠ -x) (a : V → A) (i : P) :
    2 * D.opposite a i ≤ D.valence a i * D.valence a i :=
  D.opposite_bound fun _ he => D.mass_le (hneg _ (D.mem_live.mp he).2) a i

/-- The sharper two-part bound with a distinguished sign class. -/
theorem opposite_two_parts [Fintype A] (hneg : ∀ x : A, x ≠ 0 → x ≠ -x)
    (hx : x ≠ -x) (a : V → A) (i : P) :
    2 * D.opposite a i ≤
      D.mass a i x * D.mass a i x + (D.apart a i x).card * (D.apart a i x).card := by
  apply (D.opposite_mass a i).trans
  rw [← sum_filter_add_sum_filter_not _ (fun e => a e = x ∨ a e = -x)]
  change (∑ e ∈ D.signed a i x, D.mass a i (a e)) +
    (∑ e ∈ D.apart a i x, D.mass a i (a e)) ≤ _
  apply Nat.add_le_add
  · rw [sum_eq_card_nsmul (b := D.mass a i x), D.signed_card hx, nsmul_eq_mul, Nat.cast_id]
    intro e he
    rcases (D.mem_signed.mp he).2 with h | h <;> simp [h]
  · have h := sum_le_card_nsmul (D.apart a i x) (fun e => D.mass a i (a e))
      (D.apart a i x).card (fun _ he =>
        D.mass_other (hneg _ (D.mem_live.mp (D.mem_apart.mp he).1).2) (D.mem_apart.mp he).2 a i)
    simpa using h

theorem odd_neg {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x : ZMod p) (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 2 := fun hd => (Nat.not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  exact (mul_ne_zero h2 hx) ((two_mul x).trans (eq_neg_iff_add_eq_zero.mp h))

end
end TorsionRealization.Small.Diagram
