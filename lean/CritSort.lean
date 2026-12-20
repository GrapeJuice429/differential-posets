import CritUnique
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Termination of the gcd/lcm algorithm

Every choice of incomparable pair strictly increases the sum of the
squared orders while preserving the product and the presented group.
Once the orders are pairwise comparable, sorting by size gives a
divisibility chain.
-/

namespace Critical.Combine
open Finset

variable {n : ℕ} {s t : Fin n → ℕ} {i j : Fin n}

def Step (t s : Fin n → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ ∃ i j, ¬ s i ∣ s j ∧ ¬ s j ∣ s i ∧ t = pairStep s i j

def squares (s : Fin n → ℕ) := ∑ i, s i ^ 2

def remaining (s : Fin n → ℕ) := n * (∏ i, s i)^2 - squares s

theorem pair_increases {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : ¬ x ∣ y) (h₂ : ¬ y ∣ x) :
    x^2 + y^2 < (Nat.gcd x y)^2 + (Nat.lcm x y)^2 := by
  let g := Nat.gcd x y
  let l := Nat.lcm x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hgx : g < x := lt_of_le_of_ne (Nat.gcd_le_left _ hx)
    (fun h => h₁ (h ▸ Nat.gcd_dvd_right x y : x ∣ y))
  have hgy : g < y := lt_of_le_of_ne (Nat.gcd_le_right _ hy)
    (fun h => h₂ (h ▸ Nat.gcd_dvd_left x y : y ∣ x))
  have he : g*l = x*y := Nat.gcd_mul_lcm _ _
  have h : x + y < g + l := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    nlinarith
  have hs := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  change x^2 + y^2 < g^2 + l^2
  nlinarith

theorem Step.positive (h : Step t s) : ∀ k, 0 < t k := by
  obtain ⟨hp,i,j,_,_,rfl⟩ := h
  intro k
  unfold pairStep
  split
  · exact Nat.gcd_pos_of_pos_left _ (hp _)
  · split
    · exact Nat.lcm_pos (hp _) (hp _)
    · exact hp k

theorem Step.product (h : Step t s) : (∏ k, t k) = ∏ k, s k := by
  obtain ⟨_,i,j,hij,_,rfl⟩ := h
  have hn : i ≠ j := fun he => hij (he ▸ dvd_refl _)
  have hi := mem_erase.mpr ⟨hn,mem_univ i⟩
  rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ _ hi,
    ← prod_erase_mul univ s (mem_univ j), ← prod_erase_mul _ s hi]
  have he : (∏ k ∈ (univ.erase j).erase i, pairStep s i j k) =
      ∏ k ∈ (univ.erase j).erase i, s k := by
    apply prod_congr rfl
    intro k hk
    simp only [mem_erase] at hk
    rw [pairStep,if_neg hk.1,if_neg hk.2.1]
  rw [he, pairStep, if_pos rfl, pairStep, if_neg hn.symm,if_pos rfl,
    mul_assoc,Nat.gcd_mul_lcm,mul_assoc]

theorem Step.increases (h : Step t s) : squares s < squares t := by
  obtain ⟨hp,i,j,hij,hji,rfl⟩ := h
  have hn : i ≠ j := fun he => hij (he ▸ dvd_refl _)
  have hi := mem_erase.mpr ⟨hn,mem_univ i⟩
  unfold squares
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ _ hi,
    ← sum_erase_add univ (fun k => pairStep s i j k ^ 2) (mem_univ j),
    ← sum_erase_add _ (fun k => pairStep s i j k ^ 2) hi]
  have he : (∑ k ∈ (univ.erase j).erase i, pairStep s i j k ^ 2) =
      ∑ k ∈ (univ.erase j).erase i, s k ^ 2 := by
    apply sum_congr rfl
    intro k hk
    simp only [mem_erase] at hk
    rw [pairStep,if_neg hk.1,if_neg hk.2.1]
  rw [he, pairStep, if_pos rfl, pairStep, if_neg hn.symm,if_pos rfl, add_assoc,add_assoc]
  exact Nat.add_lt_add_left (pair_increases (hp i) (hp j) hij hji) _

theorem bounded (h : ∀ i, 0 < s i) : squares s ≤ n * (∏ i, s i)^2 := by
  have hp : 0 < ∏ i, s i := prod_pos fun i _ => h i
  have ht := sum_le_card_nsmul univ (fun i => s i^2) ((∏ i, s i)^2)
    (fun i hi => Nat.pow_le_pow_left (Nat.le_of_dvd hp (dvd_prod_of_mem s hi)) 2)
  rwa [card_univ,Fintype.card_fin,smul_eq_mul] at ht

theorem Step.decreases (h : Step t s) : remaining t < remaining s := by
  unfold remaining
  have hb := bounded h.positive
  rw [h.product] at hb ⊢
  have hi := h.increases
  omega

/-- No sequence of incomparable replacements can continue indefinitely. -/
theorem terminating (n : ℕ) : WellFounded (@Step n) :=
  (measure (@remaining n)).wf.mono fun _ _ h => h.decreases

theorem Step.equiv (h : Step t s) :
    Nonempty (Invariants s ≃ₗ[ℤ] Invariants t) := by
  obtain ⟨hp,i,j,hij,_,rfl⟩ := h
  have hn : i ≠ j := fun he => hij (he ▸ dvd_refl _)
  have hs := Diagonal.diagonalMap s
  have ht := hs.pair hn (Nat.gcd_pos_of_pos_left _ (hp _))
  exact ⟨hs.quotient.some.symm.trans ht.quotient.some⟩

theorem sorted (hp : ∀ i, 0 < s i) (hn : ¬∃ t, Step t s) :
    DivChain (s ∘ Tuple.sort s) := by
  intro i j hij
  have h := Tuple.monotone_sort s hij
  by_contra he
  apply hn
  refine ⟨_,hp,Tuple.sort s i,Tuple.sort s j,he,?_,rfl⟩
  intro hd
  exact he (dvd_of_eq (le_antisymm h (Nat.le_of_dvd (hp _) hd)))

theorem combine (hp : ∀ i, 0 < s i) :
    ∃ t, Relation.ReflTransGen (fun a b => Step b a) s t ∧
      DivChain (t ∘ Tuple.sort t) ∧
      Nonempty (Invariants s ≃ₗ[ℤ] Invariants (t ∘ Tuple.sort t)) := by
  induction s using (terminating n).induction with
  | h s ih =>
    by_cases h : ∃ t, Step t s
    · obtain ⟨t,ht⟩ := h
      obtain ⟨u,hu,hc,he⟩ := ih t ht ht.positive
      exact ⟨u,hu.head ht,hc,⟨ht.equiv.some.trans he.some⟩⟩
    · exact ⟨s,.refl, sorted hp h,
        ⟨(LinearEquiv.piCongrLeft ℤ (fun i => ZMod (s i)) (Tuple.sort s)).symm⟩⟩

end Critical.Combine
