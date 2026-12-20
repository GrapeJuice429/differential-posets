import BinaryCirculant

/-!
# Regular binary constructions

On the first n points take all jumps of lengths 1 through h in either
direction. At every remaining point use the same number of designated
slots, all going into the first part. This keeps every star's saving
unchanged while varying the weight.
-/
namespace TorsionRealization.Binary
open Finset
noncomputable section

variable {r h n : ℕ}

lemma regular_template (hr : r + 4 = 4 * h) (hh : 3 ≤ h) :
    Template r (2*h) 0 (saved r (2*h) 0 0) := by
  apply Template.regular (by rw [Nat.even_iff]; omega) <;> omega

lemma regular_balance {P : Type} [DecidableEq P] {slots : P → Finset P}
    (hr : r + 4 = 4 * h) (hh : 3 ≤ h) (size : ∀ p, (slots p).card = 2*h) :
    Balanced r slots (fun _ => ∅) := by
  intro p q ne
  simp only [load,notMem_empty,if_false,size]
  by_cases hp : q ∈ slots p <;> by_cases hq : p ∈ slots q <;>
    simp only [hp,hq,and_self,if_true,if_false,false_and,and_false] <;> omega

def regularRanks (r h : ℕ) := edgeRanks r (r * saved r (2*h) 0 0)

namespace Regular

abbrev Points (r n : ℕ) := ZMod n ⊕ Fin (r - n)

def slots (r h n : ℕ) : Points r n → Finset (Points r n)
  | .inl x => (jumps h x).image Sum.inl
  | .inr _ => (jumps h (0 : ZMod n)).image Sum.inl

lemma slot_size (hn : 2*h < n) (i : Points r n) : (slots r h n i).card = 2*h := by
  cases i <;> rw [slots,card_image_of_injective _ Sum.inl_injective,jumps_size hn]

@[simp] lemma left {x y : ZMod n} : Sum.inl y ∈ slots r h n (.inl x) ↔ y ∈ jumps h x := by
  simp [slots]

@[simp] lemma right {i : Points r n} {q : Fin (r - n)} : Sum.inr q ∉ slots r h n i := by
  cases i <;> simp [slots]

variable [NeZero n]

def live (r n : ℕ) [NeZero n] : Finset (Points r n) := univ.image Sum.inl

@[simp] lemma live_left (x : ZMod n) : Sum.inl x ∈ live r n := by simp [live]
@[simp] lemma dead_right (i : Fin (r - n)) : Sum.inr i ∉ live r n := by simp [live]

def plan (hr : r + 4 = 4*h) (hh : 3 ≤ h) (hn : 2*h < n) (nr : n ≤ r) :
    Plan r (Points r n) where
  positive := by omega
  points := by rw [Fintype.card_sum,ZMod.card,Fintype.card_fin]; omega
  slots := slots r h n
  marks _ := ∅
  save _ := saved r (2*h) 0 0
  live := live r n
  noLoop := by
    rintro (x|i)
    · exact fun e => no_loop (by omega : h < n) x (left.mp e)
    exact right
  inside _ := empty_subset _
  build p := by rw [slot_size hn,card_empty]; exact regular_template hr hh
  balance := regular_balance hr hh (slot_size hn)
  supported i _ := card_pos.mp (by rw [slot_size hn]; omega)
  reciprocal := by
    rintro (x|i) hi (y|j) hj
    · exact ⟨live_left _, left.mpr (jump_symm.mp (left.mp hj))⟩
    · exact (right hj).elim
    · exact (dead_right _ hi).elim
    · exact (dead_right _ hi).elim
  deficient := by
    rintro (x|i) hi ⟨q,hq⟩
    · exact (hi (live_left _)).elim
    exact ⟨q,hq,right⟩
  connected := by
    intro A a step p hp q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    exact jump_connected (fun z => a (.inl z)) (show 0 < h by omega)
      (fun u v huv => step _ (live_left _) _ (left.mpr huv)) x y

omit [NeZero n] in
theorem realize (hr : r + 4 = 4*h) (hh : 3 ≤ h) (hn : 2*h < n) (nr : n ≤ r) :
    Realizes r (regularRanks r h) (n*h) := by
  haveI : NeZero n := ⟨by omega⟩
  let D := plan hr hh hn nr
  refine D.realize ⟨Sum.inl 0,live_left _⟩ ?_ ?_
  · change (∑ _ : Points r n, saved r (2*h) 0 0) = _
    rw [sum_const,card_univ,D.points,smul_eq_mul]
  · change (∑ i ∈ live r n, (slots r h n i).card) = _
    simp_rw [slot_size hn]
    rw [sum_const,live,card_image_of_injective _ Sum.inl_injective,card_univ,ZMod.card,smul_eq_mul]
    ring

end Regular

theorem regular_split (hr : 8 ≤ r) (hd : 4 ∣ r) :
    Realizes r (regularRanks r (r/4 + 1)) (r * (r/4 + 1)) :=
  Regular.realize (by omega) (by omega) (by omega) le_rfl

theorem clique_cyclic (hr : 0 < r) (hd : 8 ∣ r) :
    Realizes r (regularRanks r (r/4 + 1)) ((2*(r/4 + 1)+1) * (r/4 + 1)) :=
  Regular.realize (by omega) (by omega) (by omega) (by omega)

end
end TorsionRealization.Binary
