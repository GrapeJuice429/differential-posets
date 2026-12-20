import SmallPure

/-!
# Covers of an active pair

Every companion meets one endpoint of a pair. If the opposite labels
saturate a sign class at both endpoints, a cover without an opposite
would have to consist of just one repeated label.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)
  {a : V → A} {i j : P} {b : B} {e f : V}

@[simp] theorem mem_opposed :
    f ∈ D.opposed a e b ↔ f ∈ D.peers a e b ∧ a f = -a e := mem_filter

theorem pair_meet (hl : D.line e = {i, j}) (hb : e ∈ D.block b) (hf : f ∈ D.block b) :
    i ∈ D.line f ∨ j ∈ D.line f := by
  by_cases he : e = f
  · subst f
    simp only [hl, mem_insert, mem_singleton, true_or, or_true]
  obtain ⟨k, hk, hk'⟩ := (D.meet_iff he).mp ⟨b, hb, hf⟩
  have h := D.mem_line.mpr hk
  rw [hl, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact .inl (D.mem_line.mpr hk')
  · exact .inr (D.mem_line.mpr hk')

theorem peer_endpoint (hl : D.line e = {i, j}) (hb : b ∈ D.upper e)
    (hf : f ∈ D.peers a e b) : f ∈ D.live a i ∨ f ∈ D.live a j := by
  obtain ⟨_, hf', hn⟩ := D.mem_peers.mp hf
  exact (D.pair_meet hl (D.mem_upper.mp hb) hf').imp
    (fun h => D.mem_live.mpr ⟨D.mem_line.mp h, hn⟩)
    (fun h => D.mem_live.mpr ⟨D.mem_line.mp h, hn⟩)

variable {D}

theorem Solution.peer_bound (ha : D.Solution a) (he : a e ≠ 0) (hb : b ∈ D.upper e) :
    (D.peers a e b).card + r + 2 * (D.line e).card ≤
      (∑ i ∈ D.line e, D.valence a i) + 1 := by
  have hs : ((D.upper e).erase b).card ≤
      ∑ c ∈ (D.upper e).erase b, (D.peers a e c).card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun _ hc => card_pos.mpr (ha.peer_nonempty he (mem_erase.mp hc).2)
  have h := D.peer_count he
  rw [← sum_erase_add _ _ hb] at h
  rw [card_erase_of_mem hb, D.upper_card] at hs
  omega

/-- A pair whose two endpoint classes both consist of `±a e` needs an opposite
in every cover if the peer bound is below the minimum number of equal labels. -/
theorem Solution.opposite_needed {p : ℕ} [Fact p.Prime] {a : V → ZMod p}
    (ha : D.Solution a) (he : a e ≠ 0) (hl : D.line e = {i, j}) (hb : b ∈ D.upper e)
    (hi : ∀ f ∈ D.live a i, a f = a e ∨ a f = -a e)
    (hj : ∀ f ∈ D.live a j, a f = a e ∨ a f = -a e)
    (hs : (D.peers a e b).card + 1 < p) : 0 < (D.opposed a e b).card := by
  by_contra! hn
  have heq (f : V) (hf : f ∈ D.peers a e b) : a f = a e := by
    have hh := (D.peer_endpoint hl hb hf).elim (hi f) (hj f)
    exact hh.resolve_right fun h => (Nat.not_lt.mpr hn)
      (card_pos.mpr ⟨f, D.mem_opposed.mpr ⟨hf, h⟩⟩)
  have hp := ha.peer_sum hb
  rw [sum_eq_card_nsmul heq] at hp
  have hz : (((D.peers a e b).card + 1 : ℕ) : ZMod p) * a e = 0 := by
    rw [← nsmul_eq_mul, add_smul, one_smul, hp, neg_add_cancel]
  have hd := (ZMod.natCast_eq_zero_iff _ p).mp ((mul_eq_zero.mp hz).resolve_right he)
  exact (Nat.not_le_of_gt hs) (Nat.le_of_dvd (by omega) hd)

end
end TorsionRealization.Small.Diagram
