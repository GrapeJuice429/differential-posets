import SmallRich

/-!
# The binary kernel at eight and ten has dimension at most one

Count full incidences with weight one and nonrich incidences with weight
minus two. Every nonzero solution gives a positive total. A triple
`a,b,a+b` can contribute at most zero at each point, since every shared
line is active for either zero or two members of this triple.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  (D : Diagram r P V B)

def incidenceWeight (a : V → ZMod 2) (i : P) : ℤ :=
  (if i ∈ D.full a then 1 else 0) - 2 * (if i ∈ (D.rich a)ᶜ then 1 else 0)

theorem incidenceWeight_sum (a : V → ZMod 2) :
    ∑ i, D.incidenceWeight a i = ((D.full a).card : ℤ) - 2 * ((D.rich a)ᶜ.card : ℤ) := by
  unfold incidenceWeight
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, ← sum_filter]
  have h (s : Finset P) : univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [h, h]
  simp

variable {D} {a b : V → ZMod 2}

theorem Solution.binary_valence_sum (ha : D.Solution a) (i : P) :
    D.valence a i = ∑ e ∈ D.shared i, if a e ≠ 0 then 1 else 0 := by
  have h : D.live a i = (D.shared i).filter fun e => a e ≠ 0 := by
    ext e
    rw [mem_filter]
    exact ⟨fun he => ⟨ha.live_shared i he, (D.mem_live.mp he).2⟩,
      fun he => D.mem_live.mpr ⟨(D.mem_shared.mp he.1).1, he.2⟩⟩
  rw [valence, h, card_filter]

theorem Solution.binary_three (ha : D.Solution a) (hb : D.Solution b) (i : P) :
    D.valence a i + D.valence b i + D.valence (a + b) i ≤ 2 * (r - 1) := by
  rw [ha.binary_valence_sum, hb.binary_valence_sum, (ha.add hb).binary_valence_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply le_trans _ (Nat.mul_le_mul_left 2 (D.shared_bound i))
  rw [mul_comm, ← Nat.cast_id (D.shared i).card, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro e _
  rw [Pi.add_apply]
  exact (by decide : ∀ x y : ZMod 2, (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) +
    (if x + y ≠ 0 then 1 else 0) ≤ 2) (a e) (b e)

private theorem weight_triple (hr : r = 8 ∨ r = 10) (x y z : ℕ)
    (h : x + y + z ≤ 2 * (r - 1)) :
    ((if x = r - 2 then 1 else 0 : ℤ) - 2 * (if ¬6 ≤ x then 1 else 0)) +
    ((if y = r - 2 then 1 else 0 : ℤ) - 2 * (if ¬6 ≤ y then 1 else 0)) +
    ((if z = r - 2 then 1 else 0 : ℤ) - 2 * (if ¬6 ≤ z then 1 else 0)) ≤ 0 := by
  split_ifs <;> omega

theorem Solution.weight_triple (ha : D.Solution a) (hb : D.Solution b)
    (hr : r = 8 ∨ r = 10) (i : P) :
    D.incidenceWeight a i + D.incidenceWeight b i + D.incidenceWeight (a + b) i ≤ 0 := by
  simp only [incidenceWeight, D.mem_full, mem_compl, D.mem_rich]
  exact Diagram.weight_triple hr _ _ _ (ha.binary_three hb i)

theorem Solution.weight_pos (ha : D.Solution a) (hr : r = 8 ∨ r = 10) (hn : a ≠ 0) :
    0 < ∑ i, D.incidenceWeight a i := by
  rw [D.incidenceWeight_sum, card_compl, D.points]
  have := ha.rich_almost hr hn
  have := ha.full_lower hr hn
  omega

theorem Solution.binary_unique (ha : D.Solution a) (hb : D.Solution b)
    (hr : r = 8 ∨ r = 10) (hna : a ≠ 0) (hnb : b ≠ 0) : a = b := by
  have hz : a + b = 0 := by
    by_contra hn
    have h : ∑ i, (D.incidenceWeight a i + D.incidenceWeight b i +
        D.incidenceWeight (a + b) i) ≤ 0 :=
      sum_nonpos fun i _ => ha.weight_triple hb hr i
    rw [sum_add_distrib, sum_add_distrib] at h
    have := ha.weight_pos hr hna
    have := hb.weight_pos hr hnb
    have := (ha.add hb).weight_pos hr hn
    omega
  funext e
  exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ (congrFun hz e)

end
end TorsionRealization.Small.Diagram
