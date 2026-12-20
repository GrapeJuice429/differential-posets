import SmallGeometry

/-!
# Counting lines and blocks

The same adjacent-line sums can be counted through the points or through the
blocks, with the diagonal contributing the differential parameter. These
identities work for arbitrary additive weights. In particular private lines
have singleton upper covers, and there are at least two at every point.
-/

namespace TorsionRealization.Small
noncomputable section
open Finset
open scoped Classical

section Sums
variable {I J : Type*} [Fintype J] {M : Type*} [AddCommMonoid M]

theorem sum_fibers (s : Finset I) (F : I → Finset J) (f : J → M) :
    ∑ i ∈ s, ∑ j ∈ F i, f j = ∑ j, ((s.filter fun i => j ∈ F i).card) • f j := by
  calc
    _ = ∑ i ∈ s, ∑ j, if j ∈ F i then f j else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const]

theorem card_fibers (s : Finset I) (F : I → Finset J) :
    ∑ i ∈ s, (F i).card = ∑ j, (s.filter fun i => j ∈ F i).card := by
  simpa using sum_fibers s F (fun _ => (1 : ℕ))

omit [Fintype J] in
theorem card_filter_partition (s : Finset J) (p : J → Prop) [DecidablePred p]
    [DecidablePred (fun x => ¬p x)] :
    (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  simpa using sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

omit [Fintype J] in
theorem all_eq_of_sum_eq {s : Finset J} {f g : J → ℕ}
    (hle : ∀ j ∈ s, f j ≤ g j) (he : ∑ j ∈ s, f j = ∑ j ∈ s, g j)
    {j : J} (hj : j ∈ s) : f j = g j := by
  by_contra hn
  exact (sum_lt_sum hle ⟨j, hj, lt_of_le_of_ne (hle j hj) hn⟩).ne he

end Sums

namespace Diagram
variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {M : Type*} [AddCommMonoid M] {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

theorem star_inter {i j : P} (hij : i ≠ j) : (D.star i ∩ D.star j).card = 1 := by
  obtain ⟨v, hv, hu⟩ := D.pair i j hij
  rw [card_eq_one]
  refine ⟨v, ?_⟩
  ext w
  rw [mem_inter, mem_singleton]
  exact ⟨hu w, fun h => h.symm ▸ hv⟩

/-- All other points are used exactly once by the lines at a point. -/
theorem star_budget (i : P) :
    ∑ e ∈ D.star i, ((D.line e).card - 1) = r - 1 := by
  calc
    _ = ∑ e ∈ D.star i, ((D.line e).erase i).card :=
      sum_congr rfl fun _ he => (card_erase_of_mem (D.mem_line.mpr he)).symm
    _ = ∑ j : P, if j = i then 0 else 1 := by
      rw [card_fibers (D.star i) (fun e => (D.line e).erase i)]
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp
      · rw [if_neg h]
        have he : (D.star i).filter (fun e => j ∈ (D.line e).erase i) = D.star i ∩ D.star j := by
          ext e
          simp [h]
        rw [he, D.star_inter (Ne.symm h)]
    _ = r - 1 := by
      have he (j : P) : (if j = i then 0 else 1 : ℕ) = if ¬j = i then 1 else 0 := by simp
      simp_rw [he]
      rw [← sum_filter]
      have h : univ.filter (fun j => ¬j = i) = univ.erase i := by ext; simp
      rw [h, sum_const, card_erase_of_mem (mem_univ i), card_univ, D.points]
      simp

/-- Nonprivate lines at a point. -/
def shared (i : P) := (D.star i).filter fun e => 2 ≤ (D.line e).card

@[simp] theorem mem_shared {i : P} {e : V} :
    e ∈ D.shared i ↔ e ∈ D.star i ∧ 2 ≤ (D.line e).card := mem_filter

theorem shared_bound (i : P) : (D.shared i).card ≤ r - 1 := by
  rw [← D.star_budget i, card_eq_sum_ones]
  apply le_trans _ (sum_le_sum_of_subset (s := D.shared i) (filter_subset _ _))
  exact sum_le_sum fun e he => Nat.le_sub_one_of_lt (D.mem_shared.mp he).2

theorem private_count (i : P) : 2 ≤ ((D.star i).filter fun e => D.line e = {i}).card := by
  have he : (D.star i).filter (fun e => ¬2 ≤ (D.line e).card) =
      (D.star i).filter fun e => D.line e = {i} := by
    ext e
    simp only [mem_filter, and_congr_right_iff]
    intro h
    constructor
    · intro h'
      have hpos := card_pos.mpr (D.line_nonempty e)
      obtain ⟨j, hj⟩ := card_eq_one.mp (show (D.line e).card = 1 by omega)
      have hi := D.mem_line.mpr h
      rw [hj, mem_singleton] at hi
      rwa [hi]
    · intro h'
      rw [h', card_singleton]
      omega
  have ht := card_filter_partition (D.star i) (fun e => 2 ≤ (D.line e).card)
  rw [he, D.size] at ht
  have hs := D.shared_bound i
  unfold shared at hs
  have := D.positive
  omega

theorem has_private (i : P) : ∃ e, D.line e = {i} := by
  obtain ⟨e, he⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (D.private_count i))
  exact ⟨e, (mem_filter.mp he).2⟩

theorem common_all (e f : V) :
    (D.upper e ∩ D.upper f).card =
      (D.line e ∩ D.line f).card + if f = e then r else 0 := by
  by_cases h : f = e
  · subst f
    simp [D.upper_card, Nat.add_comm]
  · rw [if_neg h, add_zero, D.common (Ne.symm h)]

/-- Weighted two-step counts, with a contribution of `r` on the diagonal. -/
theorem transfer (e : V) (w : V → M) :
    ∑ b ∈ D.upper e, ∑ f ∈ D.block b, w f =
      (∑ i ∈ D.line e, ∑ f ∈ D.star i, w f) + r • w e := by
  rw [sum_fibers, sum_fibers]
  have he (f : V) :
      ((D.upper e).filter fun b => f ∈ D.block b).card • w f =
        ((D.line e).filter fun i => f ∈ D.star i).card • w f +
        if f = e then r • w f else 0 := by
    have hu : (D.upper e).filter (fun b => f ∈ D.block b) = D.upper e ∩ D.upper f := by
      ext b
      simp
    have hl : (D.line e).filter (fun i => f ∈ D.star i) = D.line e ∩ D.line f := by
      ext i
      simp
    rw [hu, hl, D.common_all, add_smul]
    split <;> simp
  simp_rw [he]
  rw [sum_add_distrib, Fintype.sum_ite_eq']

/-- Counting only the neighbors in `S`, excluding the initial line. -/
theorem transfer_card (e : V) (S : Finset V) :
    ∑ b ∈ D.upper e, ((D.block b ∩ S).erase e).card =
      ∑ i ∈ D.line e, ((D.star i ∩ S).erase e).card := by
  let w (f : V) : ℕ := if f ∈ S ∧ f ≠ e then 1 else 0
  have he (t : Finset V) : ∑ f ∈ t, w f = ((t ∩ S).erase e).card := by
    unfold w
    rw [← sum_filter, sum_const]
    have ht : t.filter (fun f => f ∈ S ∧ f ≠ e) = (t ∩ S).erase e := by
      ext f
      simp
      tauto
    simp [ht]
  have h := D.transfer e w
  simp_rw [he] at h
  simpa [w] using h

/-- Some upper cover of every private line contains that line alone. -/
theorem private_singleton {i : P} {e : V} (he : D.line e = {i}) :
    ∃ b, D.block b = {e} := by
  by_contra! hn
  have hle : (D.upper e).card ≤ ∑ b ∈ D.upper e, ((D.block b).erase e).card := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro b hb
    have hmem := D.mem_upper.mp hb
    apply Nat.one_le_iff_ne_zero.mpr
    rw [Ne, card_eq_zero, erase_eq_empty_iff]
    exact not_or.mpr ⟨nonempty_iff_ne_empty.mp ⟨e, hmem⟩, hn b⟩
  have heim : e ∈ D.star i := D.mem_line.mp (by rw [he]; exact mem_singleton_self _)
  have h := D.transfer_card e univ
  simp only [inter_univ, he, sum_singleton, card_erase_of_mem heim, D.size] at h
  rw [D.upper_card, he, card_singleton, h] at hle
  omega

/-- Exchange the two orders of summation over active incidences. -/
theorem live_sum (a : V → A) (w : P → V → M) :
    ∑ i, ∑ e ∈ D.live a i, w i e = ∑ e ∈ active a, ∑ i ∈ D.line e, w i e := by
  calc
    _ = ∑ i, ∑ e ∈ active a, if i ∈ D.line e then w i e else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      have h : D.live a i = (active a).filter fun e => i ∈ D.line e := by
        ext e
        simp [and_comm]
      rw [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      simp [line]

variable {D} {a : V → A}

theorem Solution.private_zero (ha : D.Solution a) {e : V} {i : P} (he : D.line e = {i}) :
    a e = 0 := by
  obtain ⟨b, hb⟩ := D.private_singleton he
  simpa [hb] using ha b

theorem Solution.line_size (ha : D.Solution a) {e : V} (he : a e ≠ 0) :
    2 ≤ (D.line e).card := by
  have := card_pos.mpr (D.line_nonempty e)
  by_contra h
  obtain ⟨i, hi⟩ := card_eq_one.mp (show (D.line e).card = 1 by omega)
  exact he (ha.private_zero hi)

theorem Solution.star_zero (ha : D.Solution a) (i : P) :
    ∑ e ∈ D.star i, a e = 0 := by
  obtain ⟨e, he⟩ := D.has_private i
  have h := D.transfer e a
  have hz := ha.private_zero he
  unfold Solution at ha
  simpa [ha, he, hz] using h.symm

theorem Solution.live_zero (ha : D.Solution a) (i : P) : ∑ e ∈ D.live a i, a e = 0 := by
  rw [live, sum_filter]
  have he (e : V) : (if a e ≠ 0 then a e else 0) = a e := by split <;> simp_all
  simp only [he]
  exact ha.star_zero i

theorem Solution.annihilate (ha : D.Solution a) (e : V) : r • a e = 0 := by
  have h := D.transfer e a
  have hz := ha.star_zero
  unfold Solution at ha
  simpa [ha, hz] using h.symm

end Diagram
end
end TorsionRealization.Small
