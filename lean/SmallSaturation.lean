import SmallAllocation

/-!
# Equality for a projected sign class

After the exclusion of nonpairs, (15) forces full valence, no other
binary-active labels, and equal multiplicities of both signs. Every
cover of such a pair now has cost exactly three.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {A : Type*} [AddCommGroup A]
  (D : Diagram 12 P V B)

structure Saturated (F : A →+ ZMod 2) (a : V → A) (x : A) (i : P) : Prop where
  positive : 0 < D.mass a i x
  full : D.valence a i = 11
  binary : D.mass a i x = D.valence (F ∘ a) i
  balance : D.count a i x = D.count a i (-x)

variable {D} {F : A →+ ZMod 2} {a : V → A} {x : A} {i : P} {e f : V} {b : B}

theorem Solution.penalty_zero (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (i : P) : D.penalty F a x i = 0 := by
  have hsum := ha.penalty_sum h
  have he : ∑ e ∈ signLines a x, 18 * (((D.line e).card : ℤ) - 2) = 0 := by
    apply sum_eq_zero
    intro e he
    rw [ha.signed_pair h hex he]
    norm_num
  rw [he] at hsum
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => ha.penalty_nonneg h j)).mp
    (le_antisymm hsum (sum_nonneg fun j _ => ha.penalty_nonneg h j)) i (mem_univ _)

theorem Solution.saturated_mass (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (hm : 0 < D.mass a i x) : D.Saturated F a x i := by
  have hzero := ha.penalty_zero h hex i
  have ht : D.valence a i ≤ 11 := ha.valence_bound i
  have hs := D.mass_project h a i
  have h1 : 0 ≤ 2 * (D.mass a i x : ℤ) * (11 - D.valence a i) :=
    mul_nonneg (by positivity) (by omega)
  have h2 : 0 ≤ ((D.valence (F ∘ a) i : ℤ) - D.mass a i x) * D.mass a i x :=
    mul_nonneg (by omega) (by positivity)
  have h3 := sq_nonneg ((D.count a i x : ℤ) - D.count a i (-x))
  unfold penalty at hzero
  have ht' := (mul_eq_zero.mp (show 2 * (D.mass a i x : ℤ) * (11 - D.valence a i) = 0
    by omega)).resolve_left (by omega)
  have hs' := (mul_eq_zero.mp (show
    ((D.valence (F ∘ a) i : ℤ) - D.mass a i x) * D.mass a i x = 0 by omega)).resolve_right
      (by omega)
  have hd := sq_eq_zero_iff.mp (show ((D.count a i x : ℤ) - D.count a i (-x)) ^ 2 = 0 by omega)
  exact ⟨hm, by omega, by omega, by omega⟩

theorem Solution.saturated (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (he : e ∈ D.signed a i x) : D.Saturated F a x i := by
  apply ha.saturated_mass h hex
  rw [← D.signed_card h.neg]
  exact card_pos.mpr ⟨e, he⟩

theorem Saturated.live_eq (hs : D.Saturated F a x i) (h : OddDirection F x) :
    D.signed a i x = D.live (F ∘ a) i :=
  eq_of_subset_of_card_le (D.signed_project h a i)
    ((D.signed_card h.neg a i).trans hs.binary).symm.le

theorem Saturated.both (hs : D.Saturated F a x i) :
    0 < D.count a i x ∧ 0 < D.count a i (-x) := by
  have h := hs.positive
  unfold mass at h
  have := hs.balance
  omega

theorem Saturated.score (hs : D.Saturated F a x i) (he : a e = x ∨ a e = -x) :
    D.score3 F a e i = 22 := by
  have h := hs.binary
  unfold mass at h
  have := hs.balance
  unfold score3
  rw [hs.full]
  rcases he with he | he <;> rw [he]
  · omega
  · rw [neg_neg]
    omega

theorem Solution.signed_price (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (he : e ∈ signLines a x) (hb : b ∈ D.upper e) :
    D.price F a e b = 3 := by
  have hs := (mem_signLines.mp he).2
  apply ha.score3_tight (h.project_ne hs) (h.sign_ne hs) _ hb
  rw [sum_eq_card_nsmul (b := (22 : ℤ)) (fun _ hi =>
    (ha.saturated h hex (D.mem_signed_iff.mpr ⟨hi, he⟩)).score hs),
    ha.signed_pair h hex he, nsmul_eq_mul]
  norm_num

theorem Solution.signed_contact (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (he : e ∈ D.signed a i x) (hf : f ∈ D.live a i)
    (hf' : F (a f) = 0) : a f + a e = -a e := by
  obtain ⟨hi, he'⟩ := D.mem_signed_iff.mp he
  have hs := (mem_signLines.mp he').2
  have hp := h.project_ne hs
  have hne : f ≠ e := fun hh => hp (hh ▸ hf')
  obtain ⟨b, hb, hb'⟩ := (D.meet_iff hne.symm).mpr
    ⟨i, D.mem_line.mp hi, (D.mem_live.mp hf).1⟩
  have hbe := D.mem_upper.mpr hb
  have hprice := ha.signed_price h hex he' hbe
  obtain ⟨g, hg, hg', hgn, hsum⟩ := ha.price_three hp hbe hprice
    (D.mem_peers.mpr ⟨hne, hb', (D.mem_live.mp hf).2⟩) hf'
  obtain ⟨hge, hbg, _⟩ := D.mem_peers.mp hg
  obtain ⟨j, hje, hjg⟩ := (D.meet_iff hge.symm).mp ⟨b, hb, hbg⟩
  have hj := ha.saturated h hex (D.mem_signed_iff.mpr ⟨D.mem_line.mpr hje, he'⟩)
  have hg'' : g ∈ D.signed a j x := by
    rw [hj.live_eq h]
    exact D.mem_live.mpr ⟨hjg, hg'⟩
  have heq : a g = a e := by
    rcases hs with h1 | h1 <;> rcases (D.mem_signed.mp hg'').2 with h2 | h2
    · exact h2.trans h1.symm
    · exact False.elim (hgn (by rw [h2, h1]))
    · exact False.elim (hgn (by rw [h2, h1, neg_neg]))
    · exact h2.trans h1.symm
  rwa [heq] at hsum

/-- A sign class of order other than four cannot occur in such a labeling. -/
theorem Solution.no_signed_of_double (ha : D.Solution a) (h : OddDirection F x)
    (hex : D.ExtraSpace a x) (h2 : x + x ≠ -(x + x)) (he : e ∈ signLines a x) : False := by
  obtain ⟨i, hi⟩ := D.line_nonempty e
  have hs := ha.saturated h hex (D.mem_signed_iff.mpr ⟨hi, he⟩)
  obtain ⟨p, hp, hp'⟩ := D.count_pos.mp hs.both.1
  obtain ⟨q, hq, hq'⟩ := D.count_pos.mp hs.both.2
  have hp'' := D.mem_signed.mpr ⟨hp, Or.inl hp'⟩
  have hq'' := D.mem_signed.mpr ⟨hq, Or.inr hq'⟩
  have heq : D.live (F ∘ a) i = D.live a i := by
    apply Subset.antisymm (D.map_live F a i)
    intro f hf
    refine D.mem_live.mpr ⟨(D.mem_live.mp hf).1, ?_⟩
    intro hf'
    have h1 := ha.signed_contact h hex hp'' hf hf'
    have h2' := ha.signed_contact h hex hq'' hf hf'
    rw [hp'] at h1
    rw [hq'] at h2'
    have hv : -(x + x) = x + x := calc
      _ = a f := by rw [neg_add_rev]; linear_combination (norm := abel) -h1
      _ = x + x := by rw [neg_neg] at h2'; linear_combination (norm := abel) h2'
    exact h2 hv.symm
  have ht := hs.full
  have hv : D.valence (F ∘ a) i = D.valence a i := congrArg Finset.card heq
  have := hs.binary
  have := hs.balance
  unfold mass at *
  omega

end
end TorsionRealization.Small.Diagram
