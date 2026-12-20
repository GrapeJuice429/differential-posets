import BlocksCoreCounts

/-!
# Trimming the zero slots

For an index set of order t use t-h+1 of the zero slots, where h is the
order of the label group. The active slots then have r+2 occurrences
across their two endpoints, and all other slots have a strict deficit.
-/
namespace TorsionRealization.Core
open Finset
open scoped Classical
noncomputable section
variable {A X : Type} [AddCommGroup A] [Fintype A] [Fintype X]

def slots (A : Type) [Zero A] [Fintype A] (O : Finset X) : Finset (A × X) :=
  univ.filter fun v => v.1 ≠ 0 ∨ v.2 ∈ O

def trimmed (s : Rule A X) (O : Finset X) :=
  (full s).image (· ∩ slots A O)

variable (s : Rule A X) (O : Finset X)

@[simp] lemma mem_slots (v : A × X) :
    v ∈ slots A O ↔ v.1 ≠ 0 ∨ v.2 ∈ O := by simp [slots]

lemma slots_count : (slots A O).card = (Fintype.card A - 1) * Fintype.card X + O.card := by
  let nz := (univ : Finset A).erase 0
  have e : slots A O = (nz ×ˢ (univ : Finset X)) ∪ (({0} : Finset A) ×ˢ O) := by
    ext ⟨a,x⟩
    by_cases ha : a = 0 <;> simp [nz, ha]
  have d : Disjoint (nz ×ˢ (univ : Finset X)) (({0} : Finset A) ×ˢ O) := by
    rw [Finset.disjoint_left]
    intro v h k
    have a : v.1 ≠ 0 := (mem_erase.mp (mem_product.mp h).1).1
    exact a (mem_singleton.mp (mem_product.mp k).1)
  rw [e,card_union_of_disjoint d]
  simp [nz]

lemma slots_size (ha : 3 ≤ Fintype.card A)
    (ho : O.card + Fintype.card A = Fintype.card X + 1) :
    (slots A O).card = Fintype.card A * (Fintype.card X - 1) + 1 := by
  rw [slots_count]
  have ht : 1 ≤ Fintype.card X := by omega
  have e : (Fintype.card A - 1) * Fintype.card X + Fintype.card X = Fintype.card A * Fintype.card X := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card A)]
  have e' : Fintype.card A * (Fintype.card X - 1) + Fintype.card A = Fintype.card A * Fintype.card X := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
  omega

lemma zeroes_trim : (zeroes A X ∩ slots A O).card = O.card := by
  have e : zeroes A X ∩ slots A O = O.image (fun i => ((0 : A), i)) := by
    ext v
    simp [Prod.ext_iff, eq_comm]
    tauto
  rw [e,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

lemma enough (ha : 3 ≤ Fintype.card A) (ho : 2 ≤ O.card) (b : Finset (A × X))
    (hb : b ∈ full s) : 1 < (b ∩ slots A O).card := by
  by_cases hz : b = zeroes A X
  · rw [hz, zeroes_trim]
    exact ho
  have small : (b \ slots A O).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨bi,ni⟩ := mem_sdiff.mp hi
    obtain ⟨bj,nj⟩ := mem_sdiff.mp hj
    have hi0 : i.1 = 0 := by by_contra ne; exact ni ((mem_slots O _).2 (Or.inl ne))
    have hj0 : j.1 = 0 := by by_contra ne; exact nj ((mem_slots O _).2 (Or.inl ne))
    by_contra ne
    have sec : i.2 ≠ j.2 := fun e => ne (Prod.ext (hi0.trans hj0.symm) e)
    apply hz
    rw [determined s hb bi bj ne,if_neg sec,if_pos ⟨hi0,hj0⟩]
  have large : 3 ≤ b.card := by
    rcases (in_full s).mp hb with ⟨x,rfl⟩ | rfl | ⟨i,j,h,rfl⟩
    · rwa [card_fiber]
    · contradiction
    · rw [trio_size s h]
  have := card_sdiff_add_card_inter b (slots A O)
  omega

lemma partition (ha : 3 ≤ Fintype.card A) (ho : 2 ≤ O.card) :
    PairPartition (slots A O) (trimmed s O) := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < O.card by omega)
  haveI : Nonempty X := ⟨x⟩
  exact (full_partition (A := A) s).trim (subset_univ _) (enough s O ha ho)

theorem totals (ha : 3 ≤ Fintype.card A) (ho : 2 ≤ O.card)
    (v : A × X) (hv : v ∈ slots A O) :
    2 * reps (trimmed s O) v + (if v.1 = 0 then Fintype.card X - 1 else 0) =
    Fintype.card A * (Fintype.card X - 1) + 2 + if v.1 = 0 then 2 else 0 := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < O.card by omega)
  haveI : Nonempty X := ⟨x⟩
  rw [trimmed, (full_partition (A := A) s).reps_trim (enough s O ha ho) hv, replication s ha]

theorem active (ha : 3 ≤ Fintype.card A) (ho : 2 ≤ O.card)
    (v : A × X) (hv : v.1 ≠ 0) :
    2 * reps (trimmed s O) v = Fintype.card A * (Fintype.card X - 1) + 2 := by
  simpa [hv] using totals s O ha ho v ((mem_slots O _).mpr (.inl hv))

theorem outside (ha : 3 ≤ Fintype.card A) (ho : 2 ≤ O.card)
    (ht : 4 ≤ Fintype.card X) (v : A × X) (hv : v.1 = 0) :
    2 * reps (trimmed s O) v < Fintype.card A * (Fintype.card X - 1) + 2 := by
  by_cases hs : v ∈ slots A O
  · have h := totals s O ha ho v hs
    rw [if_pos hv, if_pos hv] at h
    omega
  · rw [(partition s O ha ho).off hs]
    omega

end
end TorsionRealization.Core
