import SmallValence

/-!
# Weighted neighbor counts and equality in a cover

A cover touching an active line has at least one active companion. A single
companion has the opposite label. Thus counting each opposite companion
twice gives weight at least two per cover. The diagonal adjustment records
whether the initial label is its own opposite.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

def opposed (a : V → A) (e : V) (b : B) :=
  (D.peers a e b).filter fun f => a f = -a e

def weight (a : V → A) (e : V) (b : B) :=
  (D.peers a e b).card + (D.opposed a e b).card

def score (a : V → A) (e : V) (i : P) :=
  D.valence a i + D.count a i (-a e)

theorem opposed_count {e : V} {a : V → A} (he : a e ≠ 0) :
    (∑ b ∈ D.upper e, (D.opposed a e b).card) +
      (if a e = -a e then (D.line e).card else 0) =
    ∑ i ∈ D.line e, D.count a i (-a e) := by
  let s := (active a).filter fun f => a f = -a e
  have hb (b : B) : D.opposed a e b = (D.block b ∩ s).erase e := by
    ext f
    simp [opposed, s, and_assoc]
  have hi (i : P) : D.star i ∩ s = (D.live a i).filter fun f => a f = -a e := by
    ext f
    simp [s, and_assoc]
  have hδ : (if a e = -a e then (D.line e).card else 0) =
      ∑ _ ∈ D.line e, if a e = -a e then 1 else 0 := by
    split <;> simp
  simp_rw [hb]
  rw [D.transfer_card, hδ, ← sum_add_distrib]
  apply sum_congr rfl
  intro i him
  rw [hi, count]
  split
  · next h =>
    exact card_erase_add_one (mem_filter.mpr ⟨D.mem_live.mpr ⟨D.mem_line.mp him, he⟩, h⟩)
  · next h =>
    rw [add_zero, erase_eq_of_notMem]
    exact fun hh => h (mem_filter.mp hh).2

theorem score_sum {e : V} {a : V → A} (he : a e ≠ 0) :
    ∑ i ∈ D.line e, D.score a e i =
      (∑ b ∈ D.upper e, D.weight a e b) + (D.line e).card +
      (if a e = -a e then (D.line e).card else 0) := by
  simp only [score, weight, sum_add_distrib]
  rw [← D.peer_count he, ← D.opposed_count he]
  omega

variable {D} {a : V → A} {e f : V} {b : B}

theorem Solution.weight_lower (ha : D.Solution a) (he : a e ≠ 0)
    (hb : b ∈ D.upper e) : 2 ≤ D.weight a e b := by
  obtain ⟨f, hf⟩ := ha.peer_nonempty he hb
  have hp : 0 < (D.peers a e b).card := card_pos.mpr ⟨f, hf⟩
  unfold weight
  by_cases h : (D.peers a e b).card = 1
  · have ho : 0 < (D.opposed a e b).card :=
      card_pos.mpr ⟨f, mem_filter.mpr ⟨hf, ha.peer_one hb h hf⟩⟩
    omega
  · omega

theorem Solution.score_lower (ha : D.Solution a) (he : a e ≠ 0) :
    2 * r + 3 * (D.line e).card + (if a e = -a e then (D.line e).card else 0) ≤
      ∑ i ∈ D.line e, D.score a e i := by
  have h := sum_le_sum (s := D.upper e) (f := fun _ => 2) (g := fun b => D.weight a e b)
    (fun _ hb => ha.weight_lower he hb)
  rw [sum_const, D.upper_card, nsmul_eq_mul, Nat.cast_id] at h
  dsimp only at h
  rw [D.score_sum he]
  omega

theorem Solution.score_weak (ha : D.Solution a) (he : a e ≠ 0) :
    2 * r + 3 * (D.line e).card ≤ ∑ i ∈ D.line e, D.score a e i :=
  (Nat.le_add_right _ _).trans (ha.score_lower he)

theorem Solution.score_tight (ha : D.Solution a) (he : a e ≠ 0)
    (ht : ∑ i ∈ D.line e, D.score a e i =
      2 * r + 3 * (D.line e).card + (if a e = -a e then (D.line e).card else 0))
    (hb : b ∈ D.upper e) : D.weight a e b = 2 := by
  have h : ∑ _ ∈ D.upper e, (2 : ℕ) = ∑ u ∈ D.upper e, D.weight a e u := by
    rw [sum_const, D.upper_card, nsmul_eq_mul, Nat.cast_id]
    have hh := D.score_sum he
    omega
  exact (all_eq_of_sum_eq (fun _ hu => ha.weight_lower he hu) h hb).symm

theorem Solution.weight_two (ha : D.Solution a) (he : a e ≠ 0)
    (hb : b ∈ D.upper e) (hw : D.weight a e b = 2) :
    ((D.peers a e b).card = 1 ∧ ∀ f ∈ D.peers a e b, a f = -a e) ∨
    ((D.peers a e b).card = 2 ∧ ∀ f ∈ D.peers a e b, a f ≠ -a e) := by
  have hp := card_pos.mpr (ha.peer_nonempty he hb)
  unfold weight at hw
  by_cases h : (D.peers a e b).card = 1
  · exact Or.inl ⟨h, fun _ hf => ha.peer_one hb h hf⟩
  · refine Or.inr ⟨by omega, ?_⟩
    intro f hf hneg
    have ho : 0 < (D.opposed a e b).card := card_pos.mpr ⟨f, mem_filter.mpr ⟨hf, hneg⟩⟩
    omega

end
end TorsionRealization.Small.Diagram
