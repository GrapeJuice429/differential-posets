import SmallBinaryUnique

/-!
# Weights of nonzero binary solutions at eight

Every active pair saturates its neighborhood bound. A triple with all
three endpoints full would therefore require at least fifteen covers.
In fact every active line contains exactly two full points, giving
weight twenty-one or twenty-four.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

def activePairs (a : V → A) := (active a).filter fun e => (D.line e).card = 2

@[simp] theorem mem_activePairs {a : V → A} {e : V} :
    e ∈ D.activePairs a ↔ a e ≠ 0 ∧ (D.line e).card = 2 := by simp [activePairs]

theorem pairs_inter (a : V → A) (i : P) : D.star i ∩ D.activePairs a = D.pairs a i := by
  ext
  simp [and_assoc]

theorem valence_on (a : V → A) (S : Finset P) :
    ∑ i ∈ S, D.valence a i = ∑ e ∈ active a, (D.line e ∩ S).card := by
  have h := D.live_sum a (fun i _ => if i ∈ S then 1 else (0 : ℕ))
  have hs (i : P) : (∑ _ ∈ D.live a i, if i ∈ S then 1 else (0 : ℕ)) =
      if i ∈ S then D.valence a i else 0 := by
    by_cases hi : i ∈ S <;> simp [hi, valence]
  have he (e : V) : (∑ i ∈ D.line e, if i ∈ S then 1 else (0 : ℕ)) =
      (D.line e ∩ S).card := by
    rw [← sum_filter]
    have ht : (D.line e).filter (fun i => i ∈ S) = D.line e ∩ S := by ext; simp
    simp [ht]
  simp_rw [hs, he] at h
  rw [← sum_filter] at h
  simpa using h

section Eight
variable {D : Diagram 8 P V B} {a : V → ZMod 2} {i : P} {e : V} {b : B}

theorem Solution.eight_rich (ha : D.Solution a) : D.rich a = D.full a := by
  ext i
  rw [D.mem_rich, D.mem_full]
  have := ha.binary_bound (.inl rfl) i
  omega

theorem Solution.eight_full (ha : D.Solution a) (hn : a ≠ 0) : 7 ≤ (D.full a).card :=
  ha.eight_rich ▸ ha.rich_almost (.inl rfl) hn

theorem Solution.eight_pair_full (ha : D.Solution a) (he : a e ≠ 0)
    (hk : (D.line e).card = 2) : D.line e ⊆ D.full a := by
  intro i hi
  obtain ⟨j, hij, hl⟩ := D.pair_end hi hk
  rw [← ha.eight_rich]
  exact (ha.binary_pair_data (.inl rfl) he hij hl).1

theorem Solution.eight_tight (ha : D.Solution a) (he : a e ≠ 0)
    (hk : (D.line e).card = 2) (hb : b ∈ D.upper e) :
    (D.peers a e b).card = 1 := by
  apply ha.tight he _ hb
  rw [sum_eq_card_nsmul (b := 6) fun _ hi => D.mem_full.mp (ha.eight_pair_full he hk hi),
    hk, nsmul_eq_mul, Nat.cast_id]
  decide

theorem Solution.eight_not_full (ha : D.Solution a) (hi : i ∉ D.full a) :
    D.valence a i ≤ 2 := by
  have hh := ha.all_large i (m := 2) fun e he => by
    obtain ⟨hi', he'⟩ := D.mem_live.mp he
    have hk : (D.line e).card ≠ 2 :=
      fun hk => hi (ha.eight_pair_full he' hk (D.mem_line.mpr hi'))
    have := ha.line_size he'
    omega
  have := Nat.even_iff.mp (ha.binary_even i)
  omega

theorem Solution.eight_used_full (ha : D.Solution a) (he : a e ≠ 0) :
    ∃ i ∈ D.line e, i ∈ D.full a := by
  by_contra! hn
  have hs := sum_le_card_nsmul (D.line e) (fun i => D.valence a i) 2
    (fun i hi => ha.eight_not_full (hn i hi))
  rw [nsmul_eq_mul, Nat.cast_id] at hs
  have := ha.line_lower he
  omega

theorem Solution.eight_pair_capacity (ha : D.Solution a) (he : a e ≠ 0)
    (hk : (D.line e).card ≠ 2) :
    ∑ i ∈ D.line e, (D.pairs a i).card ≤ 8 + (D.line e).card := by
  have hn : e ∉ D.activePairs a := fun h => hk (D.mem_activePairs.mp h).2
  have ht := D.transfer_card e (D.activePairs a)
  have hh (i : P) : (D.star i ∩ D.activePairs a).erase e = D.pairs a i := by
    rw [erase_eq_of_notMem (fun hm => hn (mem_inter.mp hm).2), D.pairs_inter]
  simp_rw [hh] at ht
  rw [← ht, ← D.upper_card, card_eq_sum_ones (D.upper e)]
  apply sum_le_sum
  intro b hb
  apply card_le_one.mpr
  intro f hf g hg
  obtain ⟨hfe, hf'⟩ := mem_erase.mp hf
  obtain ⟨hge, hg'⟩ := mem_erase.mp hg
  obtain ⟨hbf, hf''⟩ := mem_inter.mp hf'
  obtain ⟨hbg, hg''⟩ := mem_inter.mp hg'
  obtain ⟨hfa, hfk⟩ := D.mem_activePairs.mp hf''
  obtain ⟨hga, _⟩ := D.mem_activePairs.mp hg''
  by_contra hfg
  have hs := ha.eight_tight hfa hfk (D.mem_upper.mpr hbf)
  exact hge (card_le_one.mp hs.le g (D.mem_peers.mpr ⟨Ne.symm hfg, hbg, hga⟩)
    e (D.mem_peers.mpr ⟨hfe.symm, D.mem_upper.mp hb, he⟩))

theorem Solution.eight_two_full (ha : D.Solution a) (he : a e ≠ 0) :
    (D.line e ∩ D.full a).card = 2 := by
  by_cases hk : (D.line e).card = 2
  · rwa [inter_eq_left.mpr (ha.eight_pair_full he hk)]
  obtain ⟨i, hi, hi'⟩ := ha.eight_used_full he
  have h3 := (ha.full_triple (.inl rfl) hi' (D.mem_live.mpr ⟨D.mem_line.mp hi, he⟩) hk).1
  have hn : a ≠ 0 := fun h => he (congrFun h e)
  have hle := card_le_univ (D.line e ∪ D.full a)
  rw [D.points] at hle
  have hcount := card_union_add_card_inter (D.line e) (D.full a)
  have hfull := ha.eight_full hn
  have hge : 2 ≤ (D.line e ∩ D.full a).card := by omega
  by_contra h
  have hsub : D.line e ⊆ D.full a := by
    have ht := eq_of_subset_of_card_le (inter_subset_left (s₁ := D.line e) (s₂ := D.full a))
      (by omega)
    exact inter_eq_left.mp ht
  have hp : ∑ _ ∈ D.line e, 5 ≤ ∑ j ∈ D.line e, (D.pairs a j).card := by
    apply sum_le_sum
    intro j hj
    have hv := D.mem_full.mp (hsub hj)
    have := ha.nearly_max (i := j) (by omega)
    omega
  rw [sum_const, h3, nsmul_eq_mul, Nat.cast_id] at hp
  have := ha.eight_pair_capacity he hk
  omega

theorem Solution.eight_weight (ha : D.Solution a) (hn : a ≠ 0) :
    (active a).card = 21 ∨ (active a).card = 24 := by
  have hh := D.valence_on a (D.full a)
  rw [sum_eq_card_nsmul (b := 6) fun _ hi => D.mem_full.mp hi,
    sum_eq_card_nsmul (b := 2) fun _ he => ha.eight_two_full (mem_active.mp he),
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id] at hh
  have := ha.eight_full hn
  have := (card_le_univ (D.full a)).trans_eq D.points
  omega

end Eight
end
end TorsionRealization.Small.Diagram
