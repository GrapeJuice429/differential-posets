import SmallPressure

/-!
# Equation (14) at equality

With exactly thirty-two units of endpoint weight, a cover of the pair
contains either one additional active line with its own label, or one of
each of the other two labels. Thus the combined counts of the other
labels at the two endpoints agree.
-/

namespace TorsionRealization.Small
noncomputable section
open Finset
open scoped Classical

def contrast (y z u : Bits) : ℤ := (if u = y then 1 else 0) - (if u = z then 1 else 0)

theorem Palette.balance {x y z u v : Bits} (hp : Palette x y z)
    (hu : u ≠ 0) (hv : v ≠ 0) (hux : u ≠ x) (hvx : v ≠ x) (hs : u + v = x) :
    contrast y z u + contrast y z v = 0 := by
  have hne : u ≠ v := by
    rintro rfl
    exact hp.hx (hs.symm.trans ((eq_neg_iff_add_eq_zero.mp (bits_neg u).symm)))
  rcases (hp.covers hu).resolve_left hux with hu' | hu' <;>
    rcases (hp.covers hv).resolve_left hvx with hv' | hv'
  · exact False.elim (hne (hu'.trans hv'.symm))
  · simp [contrast, hu', hv', hp.yz, hp.yz.symm]
  · simp [contrast, hu', hv', hp.yz, hp.yz.symm]
  · exact False.elim (hne (hu'.trans hv'.symm))

namespace Diagram

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] (D : Diagram 12 P V B)
  {a : V → Bits} {i j : P} {x y z : Bits} {e : V} {b : B}

theorem contrast_sum (hy : y ≠ 0) (hz : z ≠ 0) (a : V → Bits) (i : P) :
    ∑ f ∈ D.star i, contrast y z (a f) =
      (D.count a i y : ℤ) - (D.count a i z : ℤ) := by
  have hh : ∑ f ∈ D.live a i, contrast y z (a f) = ∑ f ∈ D.star i, contrast y z (a f) := by
    apply sum_subset (show D.live a i ⊆ D.star i from fun _ he => (D.mem_live.mp he).1)
    intro f hf hn
    have hf' : a f = 0 := by_contra fun h => hn (D.mem_live.mpr ⟨hf, h⟩)
    simp [contrast, hf', hy.symm, hz.symm]
  rw [← hh]
  unfold contrast count
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, mul_one]
  congr 3 <;> ext <;> simp

theorem contrast_peers (hp : Palette x y z) (he : a e = x) (hb : b ∈ D.upper e) :
    ∑ f ∈ D.block b, contrast y z (a f) = ∑ f ∈ D.peers a e b, contrast y z (a f) := by
  rw [← sum_erase_add _ _ (D.mem_upper.mp hb), he,
    show contrast y z x = 0 by simp [contrast, hp.xy, hp.xz], add_zero]
  symm
  apply sum_subset
  · intro f hf
    exact mem_erase.mpr ⟨(D.mem_peers.mp hf).1, (D.mem_peers.mp hf).2.1⟩
  · intro f hf hn
    have hf' : a f = 0 := by_contra fun h => hn (D.mem_peers.mpr
      ⟨(mem_erase.mp hf).1, (mem_erase.mp hf).2, h⟩)
    simp [contrast, hf', hp.hy.symm, hp.hz.symm]

variable {D}

theorem Solution.contrast_zero (ha : D.Solution a) (hp : Palette x y z) (he : a e = x)
    (hb : b ∈ D.upper e) (hw : D.weight a e b = 2) :
    ∑ f ∈ D.block b, contrast y z (a f) = 0 := by
  rw [D.contrast_peers hp he hb]
  have he' : a e ≠ 0 := he ▸ hp.hx
  rcases ha.weight_two he' hb hw with h1 | h2
  · obtain ⟨f, hf⟩ := card_eq_one.mp h1.1
    have hl := h1.2 f (by rw [hf]; simp)
    rw [bits_neg, he] at hl
    rw [hf, sum_singleton, hl]
    simp [contrast, hp.xy, hp.xz]
  · obtain ⟨f, g, hfg, hf⟩ := card_eq_two.mp h2.1
    have hfm : f ∈ D.peers a e b := by rw [hf]; simp
    have hgm : g ∈ D.peers a e b := by rw [hf]; simp
    have hfx := h2.2 f hfm
    have hgx := h2.2 g hgm
    have hs := ha.peer_sum hb
    rw [hf, sum_pair hfg, bits_neg, he] at hs
    rw [bits_neg, he] at hfx hgx
    rw [hf, sum_pair hfg]
    exact hp.balance (D.mem_peers.mp hfm).2.2 (D.mem_peers.mp hgm).2.2 hfx hgx hs

theorem Solution.pressure_balance (ha : D.Solution a) (hp : Palette x y z)
    (he : a e = x) (hij : i ≠ j) (hl : D.line e = {i, j})
    (hw : D.pressure a i x + D.pressure a j x = 32) :
    D.count a i y + D.count a j y = D.count a i z + D.count a j z := by
  have he' : a e ≠ 0 := he ▸ hp.hx
  have ht : ∑ p ∈ D.line e, D.score a e p =
      2 * 12 + 3 * (D.line e).card + (@ite ℕ (a e = -a e) (Classical.propDecidable _) (D.line e).card 0) := by
    rw [hl, card_pair hij, sum_pair hij, bits_neg, if_pos rfl, score, score, bits_neg, he]
    exact hw
  have hh := D.transfer e (fun f => contrast y z (a f))
  rw [sum_eq_zero (fun _ hb => ha.contrast_zero hp he hb (ha.score_tight he' ht hb)),
    hl, sum_pair hij, D.contrast_sum hp.hy hp.hz, D.contrast_sum hp.hy hp.hz, he,
    show contrast y z x = 0 by simp [contrast, hp.xy, hp.xz], smul_zero, add_zero] at hh
  omega

end Diagram
end
end TorsionRealization.Small
