import SmallOpposite
import SmallPairs

/-!
# Pure and nearly pure sign classes

At a pure point a modular zero sum forces a congruence on the two
multiplicities. A single outlier rules out a difference of one.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)
  {a : V → A} {i : P} {x : A}

theorem count_pos : 0 < D.count a i x ↔ ∃ e ∈ D.live a i, a e = x := by
  simp [count, card_pos, Finset.Nonempty]

theorem opposite_pure (hx : x ≠ -x) (hm : D.mass a i x = D.valence a i) :
    D.opposite a i = 2 * D.count a i x * D.count a i (-x) := by
  have h := D.apart_card hx a i
  have he := card_eq_zero.mp (show (D.apart a i x).card = 0 by omega)
  rw [D.opposite_split hx, he, sum_empty, add_zero]

theorem opposite_nearly_pure (hneg : ∀ y : A, y ≠ 0 → y ≠ -y)
    (hx : x ≠ -x) (hm : D.mass a i x + 1 = D.valence a i) :
    D.opposite a i = 2 * D.count a i x * D.count a i (-x) := by
  have h := D.apart_card hx a i
  obtain ⟨e, he⟩ := card_eq_one.mp (show (D.apart a i x).card = 1 by omega)
  rw [D.opposite_split hx, he, sum_singleton, add_eq_left]
  obtain ⟨hl, hn⟩ := D.mem_apart.mp (show e ∈ D.apart a i x by rw [he]; simp)
  by_contra hyp
  obtain ⟨f, hf, hf'⟩ := D.count_pos.mp (Nat.pos_of_ne_zero hyp)
  have hf'' : f ∈ D.apart a i x := by
    apply D.mem_apart.mpr
    refine ⟨hf, ?_⟩
    rw [hf']
    rintro (h' | h')
    · exact hn (.inr (neg_eq_iff_eq_neg.mp h'))
    · exact hn (.inl (neg_injective h'))
  rw [he, mem_singleton] at hf''
  exact hneg _ (D.mem_live.mp hl).2 (hf'' ▸ hf')

variable {D}

theorem Solution.pure_sum (ha : D.Solution a) (hx : x ≠ -x)
    (hm : D.mass a i x = D.valence a i) :
    D.count a i x • x + D.count a i (-x) • (-x) = 0 := by
  have h := D.apart_card hx a i
  have he := card_eq_zero.mp (show (D.apart a i x).card = 0 by omega)
  have h' := D.split_sum hx a i id
  simp only [id_eq, he, sum_empty, add_zero, ha.live_zero] at h'
  exact h'.symm

theorem Solution.pure_mod {p : ℕ} [Fact p.Prime] {a : V → ZMod p} {x : ZMod p}
    (ha : D.Solution a) (hx : x ≠ -x) (hm : D.mass a i x = D.valence a i) :
    (p : ℤ) ∣ (D.count a i x : ℤ) - D.count a i (-x) := by
  have h := ha.pure_sum hx hm
  have hx0 : x ≠ 0 := fun he => hx (by simp [he])
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply (mul_eq_zero.mp (show (((D.count a i x : ℤ) - D.count a i (-x) : ℤ) : ZMod p) * x = 0 from
    ?_)).resolve_right hx0
  push_cast
  rw [sub_mul]
  simpa only [nsmul_eq_mul, mul_neg, sub_eq_add_neg] using h

theorem Solution.one_outlier (ha : D.Solution a) (hx : x ≠ -x)
    (hm : D.mass a i x + 1 = D.valence a i) :
    D.count a i x ≠ D.count a i (-x) + 1 ∧ D.count a i (-x) ≠ D.count a i x + 1 := by
  have h := D.apart_card hx a i
  obtain ⟨e, he⟩ := card_eq_one.mp (show (D.apart a i x).card = 1 by omega)
  obtain ⟨_, hn⟩ := D.mem_apart.mp (show e ∈ D.apart a i x by rw [he]; simp)
  have h' := D.split_sum hx a i id
  simp only [id_eq, he, sum_singleton, ha.live_zero, smul_neg] at h'
  have h'' := eq_neg_of_add_eq_zero_right h'.symm
  constructor
  · intro ht
    exact hn (.inr (by simpa [ht, add_smul, add_right_comm] using h''))
  · intro ht
    exact hn (.inl (by simpa [ht, add_smul, add_assoc, neg_add_rev, add_comm] using h''))

end
end TorsionRealization.Small.Diagram
