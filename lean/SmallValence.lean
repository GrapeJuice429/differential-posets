import SmallCounting
import Mathlib.FieldTheory.Finite.Basic

/-!
# The local valence inequalities

The active neighbors of a line are counted in its upper covers and at its
points. A nonzero block entry needs at least one companion in each cover.
At a point, all active lines use disjoint sets of other points. These are
the two estimates in (9), with their equality criteria.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

/-- Other active lines meeting `e` in a block `b`. -/
def peers (a : V → A) (e : V) (b : B) : Finset V := ((D.block b ∩ active a).erase e)

@[simp] theorem mem_peers {a : V → A} {e f : V} {b : B} :
    f ∈ D.peers a e b ↔ f ≠ e ∧ f ∈ D.block b ∧ a f ≠ 0 := by
  simp [peers]

theorem peer_support (a : V → A) (e : V) (b : B) :
    ∑ f ∈ D.peers a e b, a f = ∑ f ∈ (D.block b).erase e, a f := by
  apply sum_subset
  · intro f hf
    exact mem_erase.mpr ⟨(D.mem_peers.mp hf).1, (D.mem_peers.mp hf).2.1⟩
  · intro f hf hn
    by_contra h
    exact hn (D.mem_peers.mpr ⟨(mem_erase.mp hf).1, (mem_erase.mp hf).2, h⟩)

theorem live_inter (a : V → A) (i : P) : D.star i ∩ active a = D.live a i := by
  ext e
  simp

theorem peer_count {a : V → A} {e : V} (he : a e ≠ 0) :
    (∑ b ∈ D.upper e, (D.peers a e b).card) + (D.line e).card =
      ∑ i ∈ D.line e, D.valence a i := by
  unfold peers
  rw [D.transfer_card, card_eq_sum_ones (D.line e), ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [D.live_inter]
  exact card_erase_add_one (D.mem_live.mpr ⟨D.mem_line.mp hi, he⟩)

theorem sum_valence (a : V → A) :
    ∑ i, D.valence a i = ∑ e ∈ active a, (D.line e).card := by
  simpa [valence] using D.live_sum a (fun _ _ => (1 : ℕ))

variable {D} {a : V → A} {e : V} {i : P} {b : B}

theorem Solution.peer_sum (ha : D.Solution a) (hb : b ∈ D.upper e) :
    ∑ f ∈ D.peers a e b, a f = -a e := by
  rw [D.peer_support]
  exact eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ (D.mem_upper.mp hb)).trans (ha b))

theorem Solution.peer_nonempty (ha : D.Solution a) (he : a e ≠ 0) (hb : b ∈ D.upper e) :
    (D.peers a e b).Nonempty := by
  by_contra hn
  have h := ha.peer_sum hb
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, eq_comm, neg_eq_zero] at h
  exact he h

theorem Solution.peer_one (ha : D.Solution a) (hb : b ∈ D.upper e)
    (h : (D.peers a e b).card = 1) {f : V} (hf : f ∈ D.peers a e b) : a f = -a e := by
  obtain ⟨g, hg⟩ := card_eq_one.mp h
  rw [hg, mem_singleton] at hf
  subst f
  simpa [hg] using ha.peer_sum hb

theorem Solution.valence_ne_one (ha : D.Solution a) (i : P) : D.valence a i ≠ 1 := by
  intro h
  obtain ⟨e, he⟩ := card_eq_one.mp h
  have hne := (D.mem_live.mp ((show e ∈ D.live a i from by rw [he]; simp))).2
  exact hne (by simpa [he] using ha.live_zero i)

theorem Solution.valence_budget (ha : D.Solution a) (i : P) :
    D.valence a i + (∑ e ∈ D.live a i, ((D.line e).card - 2)) ≤ r - 1 := by
  rw [valence, card_eq_sum_ones, ← sum_add_distrib, ← D.star_budget i]
  apply le_trans _ (sum_le_sum_of_subset (s := D.live a i) (filter_subset _ _))
  apply sum_le_sum
  intro e he
  have := ha.line_size (D.mem_live.mp he).2
  omega

theorem Solution.valence_bound (ha : D.Solution a) (i : P) : D.valence a i ≤ r - 1 :=
  (Nat.le_add_right _ _).trans (ha.valence_budget i)

theorem Solution.line_valence (ha : D.Solution a) (he : a e ≠ 0) (hi : i ∈ D.line e) :
    D.valence a i + (D.line e).card ≤ r + 1 := by
  have h := ha.valence_budget i
  have h' := single_le_sum (f := fun f => (D.line f).card - 2)
    (fun _ _ => Nat.zero_le _) (D.mem_live.mpr ⟨D.mem_line.mp hi, he⟩)
  dsimp only at h'
  have hr := D.positive
  omega

/-- The first inequality of (9), or equivalently the first bound in (12). -/
theorem Solution.line_lower (ha : D.Solution a) (he : a e ≠ 0) :
    r + 2 * (D.line e).card ≤ ∑ i ∈ D.line e, D.valence a i := by
  have h : (D.upper e).card ≤ ∑ b ∈ D.upper e, (D.peers a e b).card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun _ hb => card_pos.mpr (ha.peer_nonempty he hb)
  rw [D.upper_card] at h
  rw [← D.peer_count he]
  omega

/-- Equality in the lower bound forces just one other active line in each block. -/
theorem Solution.tight (ha : D.Solution a) (he : a e ≠ 0)
    (ht : ∑ i ∈ D.line e, D.valence a i = r + 2 * (D.line e).card)
    (hb : b ∈ D.upper e) : (D.peers a e b).card = 1 := by
  have h : ∑ _ ∈ D.upper e, (1 : ℕ) = ∑ u ∈ D.upper e, (D.peers a e u).card := by
    rw [← card_eq_sum_ones, D.upper_card]
    have hh := D.peer_count he
    omega
  exact (all_eq_of_sum_eq (fun _ hu => card_pos.mpr (ha.peer_nonempty he hu)) h hb).symm

/-- The second inequality of (9). -/
theorem Solution.line_bound (ha : D.Solution a) (he : a e ≠ 0) :
    r + (D.line e).card ≤ (D.line e).card * (r - (D.line e).card) := by
  have hle : (D.line e).card ≤ r := (card_le_univ _).trans_eq D.points
  have hs := sum_le_card_nsmul (D.line e) (fun j => D.valence a j) (r + 1 - (D.line e).card)
    fun i hi => Nat.le_sub_of_add_le (ha.line_valence he hi)
  rw [nsmul_eq_mul, Nat.cast_id, show r + 1 - (D.line e).card = r - (D.line e).card + 1
    by omega, mul_add, mul_one] at hs
  have hh := ha.line_lower he
  omega

theorem Solution.parameter_six (ha : D.Solution a) (he : a e ≠ 0) : 6 ≤ r := by
  have hk := ha.line_size he
  have hle : (D.line e).card ≤ r := (card_le_univ _).trans_eq D.points
  have h := ha.line_bound he
  rw [Nat.mul_sub] at h
  have hk' := Nat.mul_le_mul_left (D.line e).card hle
  have hh : r + (D.line e).card + (D.line e).card * (D.line e).card ≤
      (D.line e).card * r := by omega
  by_contra! hr
  have hr' : r ≤ 5 := by omega
  nlinarith [Nat.mul_le_mul_left ((D.line e).card - 1) hr',
    Nat.sub_add_cancel (show 1 ≤ (D.line e).card by omega),
    sq_nonneg (((D.line e).card : ℤ) - 2)]

theorem Solution.pairs_bound (ha : D.Solution a) (i : P) :
    D.valence a i * 2 ≤ r - 1 + ((D.live a i).filter fun e => (D.line e).card = 2).card := by
  have hle : (D.live a i).card ≤ (∑ e ∈ D.live a i, ((D.line e).card - 2)) +
      ((D.live a i).filter fun e => (D.line e).card = 2).card := by
    rw [card_eq_sum_ones (D.live a i), card_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have := ha.line_size (D.mem_live.mp he).2
    split <;> omega
  have h := ha.valence_budget i
  unfold valence at *
  omega

theorem Solution.all_large (_ha : D.Solution a) (i : P) {m : ℕ}
    (hm : ∀ e ∈ D.live a i, m + 1 ≤ (D.line e).card) : D.valence a i * m ≤ r - 1 := by
  have hle : ∑ _ ∈ D.live a i, m ≤ ∑ e ∈ D.star i, ((D.line e).card - 1) := by
    apply le_trans _ (sum_le_sum_of_subset (s := D.live a i) (filter_subset _ _))
    exact sum_le_sum fun e he => Nat.le_sub_one_of_lt (hm e he)
  simpa [sum_const, D.star_budget, valence] using hle

theorem Solution.binary_even {a : V → ZMod 2} (ha : D.Solution a) (i : P) :
    Even (D.valence a i) := by
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hsum := sum_eq_card_nsmul (s := D.live a i) (f := a) (b := (1 : ZMod 2))
    fun _ he => h1 _ (D.mem_live.mp he).2
  rw [ha.live_zero, nsmul_eq_mul, mul_one, eq_comm, ZMod.natCast_eq_zero_iff] at hsum
  exact even_iff_two_dvd.mpr hsum

end
end TorsionRealization.Small.Diagram
