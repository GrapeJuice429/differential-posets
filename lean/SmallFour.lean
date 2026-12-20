import SmallEight
import SmallPure

/-!
# Exclusion of order four at the threshold

Apply the weighted contact inequality to the labels modulo four themselves.
An odd pair requires eight opposite contacts across its two endpoints.
Each sign occurring on a pair can therefore occur at most three times at a
given endpoint. At a full point at most one binary-active line is a nonpair,
so the bound holds for either sign. This permits only six opposite contacts.
-/

namespace TorsionRealization.Small
noncomputable section
open Finset
open scoped Classical

def reduce2 : ZMod 4 →+ ZMod 2 := (ZMod.castHom (show 2 ∣ 4 by decide) _).toAddMonoidHom

theorem reduce2_zero : ∀ x, reduce2 x = 0 ↔ (2 : ℕ) • x = 0 := by decide

theorem reduce2_sign : ∀ x y, reduce2 x ≠ 0 → (reduce2 y ≠ 0 ↔ y = x ∨ y = -x) := by decide

theorem reduce2_not_neg : ∀ x, reduce2 x ≠ 0 → x ≠ -x := by decide

def binaryImage {V : Type} (a : V → ZMod 4) (e : V) := reduce2 (a e)

namespace Diagram
variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  (D : Diagram r P V B)

theorem two_count {A : Type*} [AddCommGroup A] {a : V → A} {i : P} {x : A}
    (h : 1 < D.count a i x) :
    ∃ e ∈ D.live a i, a e = x ∧ ∃ f ∈ D.live a i, a f = x ∧ e ≠ f := by
  obtain ⟨e, he, f, hf, hne⟩ := one_lt_card.mp h
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, f, (mem_filter.mp hf).1,
    (mem_filter.mp hf).2, hne⟩

theorem odd_mass (a : V → ZMod 4) (i : P) {x : ZMod 4} (hx : reduce2 x ≠ 0) :
    D.count a i x + D.count a i (-x) = D.valence (binaryImage a) i := by
  change D.mass a i x = _
  rw [← D.signed_card (reduce2_not_neg x hx)]
  have h : D.signed a i x = D.live (binaryImage a) i := by
    ext e
    rw [D.mem_signed, D.mem_live, D.mem_live, binaryImage, ← reduce2_sign _ _ hx]
    exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, fun hz => hh.2
      (by rw [hz, map_zero])⟩, hh.2⟩⟩
  rw [h]
  rfl

variable {D : Diagram 8 P V B} {a : V → ZMod 4} {i j : P} {e : V}

theorem Solution.odd_pair_opposite (ha : D.Solution a) (he : binaryImage a e ≠ 0)
    (hij : i ≠ j) (hl : D.line e = {i, j}) :
    8 ≤ D.count a i (-a e) + D.count a j (-a e) := by
  have he' : a e ≠ 0 := fun hz => he (by rw [binaryImage, hz, map_zero])
  have hh := ha.score_weak he'
  rw [hl, sum_pair hij, card_pair hij, score, score] at hh
  have := ha.valence_bound i
  have := ha.valence_bound j
  omega

theorem Solution.odd_pair_sign (ha : D.Solution a) (he : binaryImage a e ≠ 0)
    (hi : i ∈ D.line e) (hk : (D.line e).card = 2) : D.count a i (a e) ≤ 3 := by
  obtain ⟨j, hij, hl⟩ := D.pair_end hi hk
  have hop := ha.odd_pair_opposite he hij hl
  have hb : D.Solution (binaryImage a) := ha.map reduce2
  have hs := D.odd_mass a i he
  have ht := D.odd_mass a j he
  have := hb.binary_bound (.inl rfl) i
  have := hb.binary_bound (.inl rfl) j
  have he' : a e ≠ 0 := fun hz => he (by rw [binaryImage, hz, map_zero])
  have hpos : 0 < D.count a j (a e) := D.count_pos.mpr
    ⟨e, D.mem_live.mpr ⟨D.mem_line.mp (by rw [hl]; simp), he'⟩, rfl⟩
  omega

theorem Solution.odd_sign (ha : D.Solution a) (hi : i ∈ D.full (binaryImage a))
    {x : ZMod 4} (hx : reduce2 x ≠ 0) : D.count a i x ≤ 3 := by
  by_contra! ht
  obtain ⟨e, he, he', f, hf, hf', hne⟩ := D.two_count
    (show 1 < D.count a i x by omega)
  have hb : D.Solution (binaryImage a) := ha.map reduce2
  have he1 : binaryImage a e ≠ 0 := by rw [binaryImage, he']; exact hx
  have hf1 : binaryImage a f ≠ 0 := by rw [binaryImage, hf']; exact hx
  have he2 := D.mem_live.mpr ⟨(D.mem_live.mp he).1, he1⟩
  have hf2 := D.mem_live.mpr ⟨(D.mem_live.mp hf).1, hf1⟩
  have hk {g : V} (hg : g ∈ D.live (binaryImage a) i) (hg' : a g = x) :
      (D.line g).card ≠ 2 := by
    intro h
    have hh := ha.odd_pair_sign (D.mem_live.mp hg).2 (D.mem_line.mpr (D.mem_live.mp hg).1) h
    rw [hg'] at hh
    omega
  rw [D.mem_full] at hi
  exact hne (hb.nonpair_unique (by omega) he2 (hk he2 he') hf2 (hk hf2 hf'))

theorem Solution.eight_reduction (ha : D.Solution a) : binaryImage a = 0 := by
  by_contra hn
  have hb : D.Solution (binaryImage a) := ha.map reduce2
  obtain ⟨e, he, hk⟩ := hb.binary_pair (by decide) hn
  obtain ⟨i, j, hij, hl⟩ := card_eq_two.mp hk
  have hop := ha.odd_pair_opposite he hij hl
  have hx : reduce2 (-a e) ≠ 0 := by rw [map_neg, neg_ne_zero]; exact he
  have hi := ha.odd_sign (hb.eight_pair_full he hk (show i ∈ D.line e by rw [hl]; simp)) hx
  have hj := ha.odd_sign (hb.eight_pair_full he hk (show j ∈ D.line e by rw [hl]; simp)) hx
  omega

theorem Solution.eight_four (ha : D.Solution a) : (2 : ℕ) • a = 0 := by
  funext e
  exact (reduce2_zero _).mp (congrFun ha.eight_reduction e)

end Diagram
end
end TorsionRealization.Small
