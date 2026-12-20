import SmallNineClique

/-!
# The matching contradiction at nine

The positive edge outside the unique centered triple at a point has all
three of its contacts there in triangles. Equal contact totals at the two
endpoints force the edge to be outside the centered triple at both ends.
Counting the choices by edges would therefore make nine even.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  (D : Diagram 9 P V B)

def fourth (a : V → ZMod 3) (i : P) :=
  (D.red a i).filter fun e => ∀ b, D.Center a i b → e ∉ D.redBlock a b

def atEnd (a : V → ZMod 3) (i : P) (e : V) (b : B) :=
  ((D.block b ∩ D.red a i).erase e).card

variable {a : V → ZMod 3} {i j : P} {e : V} {b : B}

@[simp] theorem mem_fourth :
    e ∈ D.fourth a i ↔ e ∈ D.red a i ∧ ∀ b, D.Center a i b → e ∉ D.redBlock a b := mem_filter

theorem atEnd_sum (hij : i ≠ j) (hl : D.line e = {i, j}) (he : a e = 1) :
    (∑ b ∈ D.upper e, D.atEnd a i e b) + 1 = (D.red a i).card := by
  have hi : i ∈ D.line e := by rw [hl]; simp
  have hj : j ∈ D.line e := by rw [hl]; simp
  have hsub : D.red a i ⊆ D.star i := fun _ hf => D.mem_line.mp (D.mem_red.mp hf).1
  have hz : (D.star j ∩ D.red a i).erase e = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hfe, hf'⟩ := mem_erase.mp hf
    obtain ⟨hfj, hfi⟩ := mem_inter.mp hf'
    exact hfe (D.line_eq_of_pair hij (D.mem_red.mp hfi).1 (D.mem_line.mpr hfj) hi hj)
  unfold atEnd
  rw [D.transfer_card, hl, sum_pair hij, hz, card_empty, add_zero, inter_eq_right.mpr hsub]
  exact card_erase_add_one (D.mem_red.mpr ⟨hi, he⟩)

theorem atEnd_add (hij : i ≠ j) (hl : D.line e = {i, j}) (hb : b ∈ D.upper e) (he : a e = 1) :
    D.atEnd a i e b + D.atEnd a j e b + 1 = (D.redBlock a b).card := by
  let S (p : P) := (D.block b ∩ D.red a p).erase e
  have hm (p : P) (f : V) : f ∈ S p ↔ f ≠ e ∧ f ∈ D.block b ∧ p ∈ D.line f ∧ a f = 1 := by
    unfold S
    rw [mem_erase, mem_inter, D.mem_red]
  have hd : Disjoint (S i) (S j) := by
    apply disjoint_left.mpr
    intro f hi hj
    obtain ⟨hne, _, hi', _⟩ := (hm _ _).mp hi
    obtain ⟨_, _, hj', _⟩ := (hm _ _).mp hj
    exact hne (D.line_eq_of_pair hij hi' hj' (by rw [hl]; simp) (by rw [hl]; simp))
  have hu : S i ∪ S j = (D.redBlock a b).erase e := by
    ext f
    rw [mem_union, hm, hm, mem_erase, D.mem_redBlock]
    constructor
    · rintro (⟨h, hf, _, hf'⟩ | ⟨h, hf, _, hf'⟩) <;> exact ⟨h, hf, hf'⟩
    · rintro ⟨h, hf, hf'⟩
      exact (D.pair_meet hl (D.mem_upper.mp hb) hf).imp
        (fun hi => ⟨h, hf, hi, hf'⟩) (fun hj => ⟨h, hf, hj, hf'⟩)
  change (S i).card + (S j).card + 1 = _
  rw [← card_union_of_disjoint hd, hu]
  exact card_erase_add_one (D.mem_redBlock.mpr ⟨D.mem_upper.mp hb, he⟩)

variable {D}

theorem Nine.fourth_card (h : D.Nine a) (i : P) : (D.fourth a i).card = 1 := by
  obtain ⟨b, hb⟩ := h.has_center i
  have he : D.fourth a i = D.red a i \ D.redBlock a b := by
    ext e
    rw [D.mem_fourth, mem_sdiff]
    exact ⟨fun hh => ⟨hh.1, hh.2 b hb⟩, fun hh => ⟨hh.1, fun c hc =>
      (h.center_unique hb hc) ▸ hh.2⟩⟩
  rw [he]
  have hh := card_sdiff_add_card_eq_card hb.2
  rw [h.red_card, hb.1] at hh
  omega

theorem Nine.fourth_bound (h : D.Nine a) (he : e ∈ D.fourth a i) (hb : b ∈ D.upper e) :
    D.atEnd a i e b ≤ 1 := by
  obtain ⟨hr, hn⟩ := D.mem_fourth.mp he
  have he' := D.mem_redBlock.mpr ⟨D.mem_upper.mp hb, (D.mem_red.mp hr).2⟩
  have hsub : D.block b ∩ D.red a i ⊆ D.redBlock a b := by
    intro f hf
    exact D.mem_redBlock.mpr ⟨(mem_inter.mp hf).1, (D.mem_red.mp (mem_inter.mp hf).2).2⟩
  have hs := card_le_card hsub
  have hcard := card_erase_add_one (mem_inter.mpr ⟨D.mem_upper.mp hb, hr⟩)
  have hred := h.red_block he'
  unfold atEnd
  by_contra! ht
  have heq := eq_of_subset_of_card_le hsub (by omega)
  exact hn b ⟨by omega, fun f hf => (mem_inter.mp (heq.symm ▸ hf)).2⟩ he'

theorem Nine.fourth_swap (h : D.Nine a) (he : e ∈ D.fourth a i) (hij : i ≠ j)
    (hl : D.line e = {i, j}) : e ∈ D.fourth a j := by
  have hr := (D.mem_fourth.mp he).1
  have he' := (D.mem_red.mp hr).2
  have hr' := D.mem_red.mpr ⟨show j ∈ D.line e by rw [hl]; simp, he'⟩
  have hle (b : B) (hb : b ∈ D.upper e) : D.atEnd a i e b ≤ D.atEnd a j e b := by
    have ht := D.atEnd_add hij hl hb he'
    have hred := h.red_block (D.mem_redBlock.mpr ⟨D.mem_upper.mp hb, he'⟩)
    have := h.fourth_bound he hb
    omega
  have heq : ∑ b ∈ D.upper e, D.atEnd a i e b = ∑ b ∈ D.upper e, D.atEnd a j e b := by
    have hi := D.atEnd_sum hij hl he'
    have hj := D.atEnd_sum hij.symm (hl.trans (pair_comm _ _)) he'
    rw [h.red_card] at hi hj
    omega
  apply D.mem_fourth.mpr
  refine ⟨hr', ?_⟩
  intro b hb heb
  have hbe := D.mem_upper.mpr (D.mem_redBlock.mp heb).1
  have hcard := card_erase_add_one (mem_inter.mpr ⟨D.mem_upper.mp hbe, hr'⟩)
  have hsub : D.redBlock a b ⊆ D.block b ∩ D.red a j :=
    fun _ hf => mem_inter.mpr ⟨(D.mem_redBlock.mp hf).1, hb.2 hf⟩
  have hs := card_le_card hsub
  rw [hb.1] at hs
  have hh := (all_eq_of_sum_eq hle heq hbe).symm.trans_le (h.fourth_bound he hbe)
  unfold atEnd at hh
  omega

theorem Nine.fourth_even (h : D.Nine a) (e : V) :
    Even (univ.filter fun i => e ∈ D.fourth a i).card := by
  let S := univ.filter fun i => e ∈ D.fourth a i
  by_cases hz : S = ∅
  · change Even S.card
    rw [hz, card_empty]
    decide
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hz
  have he := (mem_filter.mp hi).2
  obtain ⟨hil, hk⟩ := h.red_edge (D.mem_fourth.mp he).1
  obtain ⟨j, hij, hl⟩ := D.pair_end hil hk
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _, h.fourth_swap he hij hl⟩
  have hsub : S ⊆ D.line e :=
    fun _ ht => (D.mem_red.mp (D.mem_fourth.mp (mem_filter.mp ht).2).1).1
  have hle := card_le_card hsub
  have hlt : 1 < S.card := one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
  change Even S.card
  rw [show S.card = 2 by omega]
  exact even_two

theorem Solution.nine_zero (ha : D.Solution a) : a = 0 := by
  by_contra hn
  have h : D.Nine a := ⟨ha, hn⟩
  have hp : Even (∑ i, (D.fourth a i).card) := by
    rw [card_fibers univ (D.fourth a)]
    exact even_sum _ (fun e _ => h.fourth_even e)
  simp only [h.fourth_card, sum_const, card_univ, D.points, nsmul_eq_mul, Nat.cast_id, mul_one] at hp
  exact (by decide : ¬Even (9 : ℕ)) hp

end
end TorsionRealization.Small.Diagram
