import BinaryOccurs

/-! # Connected circulants, with a specified orientation of the jumps -/
namespace TorsionRealization.Binary
open Finset
noncomputable section

variable {n h : ℕ}

def forward (h : ℕ) (x : ZMod n) :=
  (range h).image (fun i : ℕ => x + ((i+1 : ℕ) : ZMod n))

def backward (h : ℕ) (x : ZMod n) :=
  (range h).image (fun i : ℕ => x - ((i+1 : ℕ) : ZMod n))

def jumps (h : ℕ) (x : ZMod n) := forward h x ∪ backward h x

lemma mem_forward {x y : ZMod n} :
    y ∈ forward h x ↔ ∃ i < h, x + ((i+1 : ℕ) : ZMod n) = y := by
  simp only [forward,mem_image,mem_range]

lemma mem_backward {x y : ZMod n} :
    y ∈ backward h x ↔ ∃ i < h, x - ((i+1 : ℕ) : ZMod n) = y := by
  simp only [backward,mem_image,mem_range]

lemma reverse {x y : ZMod n} : y ∈ forward h x ↔ x ∈ backward h y := by
  rw [mem_forward,mem_backward]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,add_sub_cancel_right _ _⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,sub_add_cancel _ _⟩

lemma jump_symm {x y : ZMod n} : y ∈ jumps h x ↔ x ∈ jumps h y := by
  rw [jumps,jumps,mem_union,mem_union,reverse,reverse (x := y),or_comm]

lemma succ_jump (hp : 0 < h) (x : ZMod n) : x + 1 ∈ jumps h x :=
  mem_union_left _ (mem_forward.mpr ⟨0,hp,by simp⟩)

lemma cast_step_inj (hn : h < n) {i j : ℕ} (hi : i < h) (hj : j < h)
    (eq : ((i + 1 : ℕ) : ZMod n) = ((j + 1 : ℕ) : ZMod n)) : i = j := by
  have v := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (show i+1 < n by omega),
    ZMod.val_natCast_of_lt (show j+1 < n by omega)] at v
  omega

lemma forward_size (hn : h < n) (x : ZMod n) : (forward h x).card = h := by
  rw [forward,card_image_of_injOn,card_range]
  intro i hi j hj e
  exact cast_step_inj hn (mem_range.mp hi) (mem_range.mp hj) (add_left_cancel e)

lemma backward_size (hn : h < n) (x : ZMod n) : (backward h x).card = h := by
  rw [backward,card_image_of_injOn,card_range]
  intro i hi j hj e
  exact cast_step_inj hn (mem_range.mp hi) (mem_range.mp hj) (sub_right_injective e)

lemma no_zero_step {k : ℕ} (pos : 0 < k) (hn : k < n) : (k : ZMod n) ≠ 0 := by
  intro eq
  have v := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt hn, ZMod.val_zero] at v
  omega

lemma directions (hn : 2*h < n) (x : ZMod n) : Disjoint (forward h x) (backward h x) := by
  apply disjoint_left.mpr
  intro y hp hm
  obtain ⟨i,hi,rfl⟩ := mem_forward.mp hp
  obtain ⟨j,hj,eq⟩ := mem_backward.mp hm
  have e := (sub_eq_iff_eq_add.mp eq).symm
  rw [add_assoc,← Nat.cast_add] at e
  exact no_zero_step (show 0 < i+1+(j+1) by omega) (by omega : i+1+(j+1)<n)
    (add_left_cancel (e.trans (add_zero x).symm))

lemma jumps_size (hn : 2*h < n) (x : ZMod n) : (jumps h x).card = 2*h := by
  have small : h < n := by omega
  rw [jumps,card_union_of_disjoint (directions hn x),forward_size small,backward_size small,two_mul]

lemma no_loop (hn : h < n) (x : ZMod n) : x ∉ jumps h x := by
  have hf : x ∉ forward h x := by
    intro he
    obtain ⟨i,hi,e⟩ := mem_forward.mp he
    exact no_zero_step (show 0 < i+1 by omega) (by omega : i+1<n)
      (add_left_cancel (e.trans (add_zero x).symm))
  exact fun he => (mem_union.mp he).elim hf (fun k => hf (reverse.mpr k))

lemma jump_connected [NeZero n] {A : Type} (a : ZMod n → A) (hp : 0 < h)
    (step : ∀ x y, y ∈ jumps h x → a x = a y) (x y : ZMod n) : a x = a y := by
  have from_zero (i : ℕ) : a (i : ZMod n) = a 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,← step _ _ (succ_jump hp _),ih]
  have all (x : ZMod n) : a x = a 0 := by
    simpa only [ZMod.natCast_zmod_val] using from_zero x.val
  exact (all x).trans (all y).symm

end
end TorsionRealization.Binary
