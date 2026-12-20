import SmallCongruence
import SmallPairContacts
import SmallNeighbors

/-!
# Weighted contacts for a binary projection at twelve

Take labels in an abelian group with a homomorphism to the binary field.
Each peer of a projected active line costs one when binary-active, two
when binary-inactive, and three for an opposite label. The projected peer
count is odd, so the total cost is at least three per cover.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {A : Type*} [AddCommGroup A]
  (D : Diagram 12 P V B) (F : A →+ ZMod 2)

def price (a : V → A) (e : V) (b : B) : ℤ :=
  2 * ((D.peers a e b).card : ℤ) - (D.peers (F ∘ a) e b).card +
    2 * (D.opposed a e b).card

def score3 (a : V → A) (e : V) (i : P) : ℤ :=
  2 * (D.valence a i : ℤ) - D.valence (F ∘ a) i + 2 * D.count a i (-a e)

variable {a : V → A} {e f : V} {b : B}

theorem map_peers (a : V → A) (e : V) (b : B) :
    D.peers (F ∘ a) e b ⊆ D.peers a e b := by
  intro f hf
  obtain ⟨hne, hb, hn⟩ := D.mem_peers.mp hf
  exact D.mem_peers.mpr ⟨hne, hb, fun h => hn (by rw [Function.comp_apply, h, map_zero])⟩

theorem score3_sum (he : F (a e) ≠ 0) (hne : a e ≠ -a e) :
    ∑ i ∈ D.line e, D.score3 F a e i =
      (∑ b ∈ D.upper e, D.price F a e b) + (D.line e).card := by
  have he' : a e ≠ 0 := fun h => he (by rw [h, map_zero])
  have h₁ := D.peer_count he'
  have h₂ := D.peer_count (show (F ∘ a) e ≠ 0 from he)
  have h₃ := D.opposed_count he'
  rw [if_neg hne, add_zero] at h₃
  simp only [score3, price, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum]
  omega

variable {D F}

theorem Solution.projected_peers (ha : D.Solution a) (he : F (a e) ≠ 0) (hb : b ∈ D.upper e) :
    1 ≤ (D.peers (F ∘ a) e b).card ∧ (D.peers (F ∘ a) e b).card % 2 = 1 := by
  have hp : D.Solution (F ∘ a) := ha.map F
  have hc := Nat.even_iff.mp (hp.occupancy_even b)
  have hh : (D.peers (F ∘ a) e b).card + 1 = D.occupancy (F ∘ a) b :=
    card_erase_add_one (mem_inter.mpr ⟨D.mem_upper.mp hb, mem_active.mpr he⟩)
  omega

theorem Solution.price_lower (ha : D.Solution a) (he : F (a e) ≠ 0) (hb : b ∈ D.upper e) :
    3 ≤ D.price F a e b := by
  have hbin := ha.projected_peers he hb
  have hs := card_le_card (D.map_peers F a e b)
  unfold price
  by_cases hc : (D.peers a e b).card = 1
  · obtain ⟨f, hf⟩ := card_pos.mp (show 0 < (D.peers a e b).card by omega)
    have ho : 0 < (D.opposed a e b).card :=
      card_pos.mpr ⟨f, D.mem_opposed.mpr ⟨hf, ha.peer_one hb hc hf⟩⟩
    omega
  · omega

theorem Solution.score3_lower (ha : D.Solution a) (he : F (a e) ≠ 0) (hne : a e ≠ -a e) :
    36 + 4 * ((D.line e).card : ℤ) ≤ ∑ i ∈ D.line e, D.score3 F a e i := by
  have h : ∑ _ ∈ D.upper e, (3 : ℤ) ≤ ∑ b ∈ D.upper e, D.price F a e b :=
    sum_le_sum fun _ hb => ha.price_lower he hb
  rw [sum_const, D.upper_card, nsmul_eq_mul] at h
  rw [D.score3_sum F he hne]
  omega

theorem Solution.score3_tight (ha : D.Solution a) (he : F (a e) ≠ 0) (hne : a e ≠ -a e)
    (ht : ∑ i ∈ D.line e, D.score3 F a e i = 36 + 4 * ((D.line e).card : ℤ))
    (hb : b ∈ D.upper e) : D.price F a e b = 3 := by
  have h : ∑ _ ∈ D.upper e, (3 : ℤ) = ∑ c ∈ D.upper e, D.price F a e c := by
    rw [sum_const, D.upper_card, nsmul_eq_mul]
    rw [D.score3_sum F he hne] at ht
    omega
  exact ((sum_eq_sum_iff_of_le (fun _ hc => ha.price_lower he hc)).mp h b hb).symm

/-- At equality a binary-inactive companion needs precisely one
binary-active companion, and it cannot be opposite. -/
theorem Solution.price_three (ha : D.Solution a) (he : F (a e) ≠ 0)
    (hb : b ∈ D.upper e) (ht : D.price F a e b = 3)
    (hf : f ∈ D.peers a e b) (hf' : F (a f) = 0) :
    ∃ g ∈ D.peers a e b, F (a g) ≠ 0 ∧ a g ≠ -a e ∧ a f + a g = -a e := by
  have hbin := ha.projected_peers he hb
  have hs := D.map_peers F a e b
  have hf'' : f ∉ D.peers (F ∘ a) e b := fun h => (D.mem_peers.mp h).2.2 hf'
  have hlt : (D.peers (F ∘ a) e b).card < (D.peers a e b).card :=
    card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨f, hf, hf''⟩)
  unfold price at ht
  have hc : (D.peers a e b).card = 2 := by omega
  obtain ⟨g, hg⟩ := card_pos.mp hbin.1
  have hfg : f ≠ g := fun h => hf'' (h.symm ▸ hg)
  have heq : D.peers a e b = {f, g} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hf (singleton_subset_iff.mpr (hs hg))
    · rw [hc, card_pair hfg]
  refine ⟨g, hs hg, (D.mem_peers.mp hg).2.2, ?_, ?_⟩
  · intro hop
    have ho : 0 < (D.opposed a e b).card :=
      card_pos.mpr ⟨g, D.mem_opposed.mpr ⟨hs hg, hop⟩⟩
    omega
  · have hsum := ha.peer_sum hb
    rwa [heq, sum_pair hfg] at hsum

end
end TorsionRealization.Small.Diagram
