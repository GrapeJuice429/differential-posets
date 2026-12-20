import SmallOdd
import SmallPairContacts

/-!
# The equality case at nine

A putative nonzero ternary labeling has all pairs active and four edges
of each sign at every point. Positive edges meeting in a block therefore
come in triples, which need not share one common endpoint.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  (D : Diagram 9 P V B)

structure Nine (a : V → ZMod 3) : Prop where
  solution : D.Solution a
  nonzero : a ≠ 0

def red (a : V → ZMod 3) (i : P) := (D.live a i).filter fun e => a e = 1

def redBlock (a : V → ZMod 3) (b : B) := (D.block b).filter fun e => a e = 1

def Center (a : V → ZMod 3) (i : P) (b : B) : Prop :=
  (D.redBlock a b).card = 3 ∧ D.redBlock a b ⊆ D.red a i

variable {a : V → ZMod 3} {i j : P} {e f : V} {b c : B}

@[simp] theorem mem_red : e ∈ D.red a i ↔ i ∈ D.line e ∧ a e = 1 := by
  simp only [red, mem_filter, mem_live, mem_line]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; decide⟩, h.2⟩⟩

@[simp] theorem mem_redBlock : e ∈ D.redBlock a b ↔ e ∈ D.block b ∧ a e = 1 := mem_filter

variable {D}

private theorem neg3 (x : ZMod 3) (hx : x ≠ 0) : x ≠ -x := by
  exact (by decide : ∀ t : ZMod 3, t ≠ 0 → t ≠ -t) x hx

theorem sign3 (x : ZMod 3) (hx : x ≠ 0) : x = 1 ∨ x = -1 :=
  (by decide : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = -1) x hx

theorem Nine.valence (h : D.Nine a) (i : P) : D.valence a i = 8 :=
  (h.solution.nine_counts neg3 h.nonzero i).1

theorem Nine.edge (h : D.Nine a) (he : a e ≠ 0) : (D.line e).card = 2 := by
  obtain ⟨i, hi⟩ := D.line_nonempty e
  have := h.solution.line_valence he hi
  have := h.valence i
  have := h.solution.line_size he
  omega

theorem Nine.red_edge (h : D.Nine a) (he : e ∈ D.red a i) :
    i ∈ D.line e ∧ (D.line e).card = 2 :=
  ⟨(D.mem_red.mp he).1, h.edge (by rw [(D.mem_red.mp he).2]; decide)⟩

theorem Nine.counts (h : D.Nine a) (i : P) :
    D.count a i 1 = 4 ∧ D.count a i (-1) = 4 := by
  have hx := neg3 1 (by decide)
  have hm : D.mass a i 1 = D.valence a i := by
    rw [← D.signed_card hx]
    have he : D.signed a i 1 = D.live a i := by
      ext e
      rw [D.mem_signed]
      exact ⟨And.left, fun he => ⟨he, sign3 _ (D.mem_live.mp he).2⟩⟩
    rw [he]
    rfl
  have ho := (h.solution.nine_counts neg3 h.nonzero i).2
  rw [D.opposite_pure hx hm] at ho
  rw [h.valence] at hm
  unfold mass at hm
  have h' : (D.count a i 1 : ℤ) * (D.count a i (-1) : ℤ) = 16 := by
    have ht : D.count a i 1 * D.count a i (-1) = 16 := by rw [mul_assoc] at ho; omega
    exact_mod_cast ht
  have he : D.count a i 1 = 4 := by
    have hsq : ((D.count a i 1 : ℤ) - 4) ^ 2 = 0 := by
      have hsum : (D.count a i 1 : ℤ) + D.count a i (-1) = 8 := by omega
      linear_combination (D.count a i 1 : ℤ) * hsum - h'
    have := sq_eq_zero_iff.mp hsq
    omega
  omega

theorem Nine.red_card (h : D.Nine a) (i : P) : (D.red a i).card = 4 := by
  have h' : D.count a i 1 = (D.red a i).card := by
    unfold count red
    congr 1
    ext e
    simp only [mem_filter]
  exact h'.symm.trans (h.counts i).1

theorem Nine.red_weight (h : D.Nine a) (he : a e = 1) (hb : b ∈ D.upper e) :
    D.weight a e b = 2 := by
  have he' : a e ≠ 0 := by rw [he]; decide
  apply h.solution.score_tight he' _ hb
  simp only [score, h.valence, he, (h.counts _).2]
  rw [sum_const, h.edge he', nsmul_eq_mul, Nat.cast_id]
  decide

theorem Nine.red_block (h : D.Nine a) (he : e ∈ D.redBlock a b) :
    (D.redBlock a b).card = 1 ∨ (D.redBlock a b).card = 3 := by
  obtain ⟨hb, he'⟩ := D.mem_redBlock.mp he
  have hb' := D.mem_upper.mpr hb
  have hed (f : V) :
      f ∈ (D.redBlock a b).erase e ↔ f ∈ D.peers a e b ∧ a f = 1 := by
    rw [mem_erase, D.mem_redBlock, D.mem_peers]
    exact ⟨fun hh => ⟨⟨hh.1, hh.2.1, by rw [hh.2.2]; decide⟩, hh.2.2⟩,
      fun hh => ⟨hh.1.1, hh.1.2.1, hh.2⟩⟩
  have hc := card_erase_add_one he
  rcases h.solution.weight_two (show a e ≠ 0 by rw [he']; decide) hb'
    (h.red_weight he' hb') with h1 | h2
  · have hem : (D.redBlock a b).erase e = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hp, hf'⟩ := (hed f).mp hf
      have := h1.2 f hp
      rw [hf', he'] at this
      exact neg3 1 (by decide) this
    rw [hem, card_empty] at hc
    exact Or.inl hc.symm
  · have heq : (D.redBlock a b).erase e = D.peers a e b := by
      ext f
      rw [hed]
      refine ⟨And.left, fun hf => ⟨hf, ?_⟩⟩
      exact (sign3 _ (D.mem_peers.mp hf).2.2).resolve_right (by simpa [he'] using h2.2 f hf)
    rw [heq, h2.1] at hc
    exact Or.inr hc.symm

theorem Nine.center_unique (h : D.Nine a) (hb : D.Center a i b) (hc : D.Center a i c) :
    b = c := by
  have hu := card_le_card (union_subset hb.2 hc.2)
  have hh := card_union_add_card_inter (D.redBlock a b) (D.redBlock a c)
  rw [h.red_card] at hu
  rw [hb.1, hc.1] at hh
  obtain ⟨e, he, f, hf, hne⟩ := one_lt_card.mp
    (show 1 < (D.redBlock a b ∩ D.redBlock a c).card by omega)
  exact D.block_unique hne (D.mem_redBlock.mp (mem_inter.mp he).1).1
    (D.mem_redBlock.mp (mem_inter.mp hf).1).1 (D.mem_redBlock.mp (mem_inter.mp he).2).1
    (D.mem_redBlock.mp (mem_inter.mp hf).2).1

end
end TorsionRealization.Small.Diagram
