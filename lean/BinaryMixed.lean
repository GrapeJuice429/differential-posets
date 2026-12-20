import BinaryRegular

/-!
# The three-part graph at parameters 4t+2

There are two parts of size t+1 and one of size 2t. Join each point
of the last part to every point outside it. Four cyclic matchings join
the first two parts. Only the first part marks that quartet.
-/
namespace TorsionRealization.Binary
open Finset
noncomputable section

lemma balanced_symmetric {P : Type} [DecidableEq P] {r : ℕ} {slots marks : P → Finset P}
    (sym : ∀ ⦃p q⦄, q ∈ slots p → p ∈ slots q)
    (near : ∀ ⦃p q⦄, q ∈ slots p →
        ((slots p).card - 1 - (if q ∈ marks p then 2 else 0)) +
        ((slots q).card - 1 - (if p ∈ marks q then 2 else 0)) = r + 2)
    (far : ∀ p, (slots p).card < r) : Balanced r slots marks := by
  intro p q ne
  rw [load,load]
  by_cases h : q ∈ slots p
  · rw [if_pos ⟨h,sym h⟩,if_pos h,if_pos (sym h)]
    exact near h
  · rw [if_neg (fun he => h he.1),if_neg h,if_neg (fun k => h (sym k))]
    have := far p
    have := far q
    omega

namespace Mixed
variable {t : ℕ}

abbrev Side (t : ℕ) := ZMod (t+1)
abbrev Points (t : ℕ) := Side t ⊕ Side t ⊕ Fin (2*t)

def A (x : Side t) : Points t := .inl x
def B (x : Side t) : Points t := .inr (.inl x)
def L (x : Fin (2*t)) : Points t := .inr (.inr x)

def lower (t : ℕ) : Finset (Points t) := univ.image L
def upper (t : ℕ) : Finset (Points t) := univ.image A ∪ univ.image B
def acrossA (x : Side t) := (range 4).image (fun k : ℕ => B (x + (k : Side t)))
def acrossB (x : Side t) := (range 4).image (fun k : ℕ => A (x - (k : Side t)))

def slots : Points t → Finset (Points t)
  | .inl x => acrossA x ∪ lower t
  | .inr (.inl x) => acrossB x ∪ lower t
  | .inr (.inr _) => upper t

def marks : Points t → Finset (Points t)
  | .inl x => acrossA x
  | .inr _ => ∅

def cost : Points t → ℕ
  | .inl _ => saved (4*t+2) (2*t+4) 1 1
  | .inr (.inl _) => saved (4*t+2) (2*t+4) 0 0
  | .inr (.inr _) => saved (4*t+2) (2*t+2) 0 0

lemma lower_size : (lower t).card = 2*t := by
  rw [lower,card_image_of_injective _ (by intro x y; simp [L]),card_univ,Fintype.card_fin]

lemma upper_size : (upper t).card = 2*t+2 := by
  have d : Disjoint (univ.image (A (t := t))) (univ.image B) := by
    rw [disjoint_left]
    simp [A,B]
  rw [upper,card_union_of_disjoint d,card_image_of_injective _ (by intro x y; simp [A]),
    card_image_of_injective _ (by intro x y; simp [B]),card_univ,ZMod.card]
  omega

lemma offset_inj (ht : 3 ≤ t) {i j} (hi : i ∈ range 4) (hj : j ∈ range 4)
    (e : (i : Side t) = (j : Side t)) : i = j := by
  have h := congrArg ZMod.val e
  rw [mem_range] at hi hj
  rw [ZMod.val_natCast_of_lt (show i < t+1 by omega),
    ZMod.val_natCast_of_lt (show j < t+1 by omega)] at h
  exact h

lemma acrossA_size (ht : 3 ≤ t) (x : Side t) : (acrossA x).card = 4 := by
  rw [acrossA,card_image_of_injOn,card_range]
  intro i hi j hj e
  simp only [B,Sum.inr.injEq,Sum.inl.injEq,add_right_inj] at e
  exact offset_inj ht hi hj e

lemma acrossB_size (ht : 3 ≤ t) (x : Side t) : (acrossB x).card = 4 := by
  rw [acrossB,card_image_of_injOn,card_range]
  intro i hi j hj e
  simp only [A,Sum.inl.injEq] at e
  exact offset_inj ht hi hj (sub_right_injective e)

lemma first_size (ht : 3 ≤ t) (x : Side t) : (slots (.inl x)).card = 2*t+4 := by
  have d : Disjoint (acrossA x) (lower t) := by
    rw [disjoint_left]
    simp [acrossA,lower,B,L]
  rw [slots,card_union_of_disjoint d,acrossA_size ht,lower_size,add_comm]

lemma second_size (ht : 3 ≤ t) (x : Side t) : (slots (.inr (.inl x))).card = 2*t+4 := by
  have d : Disjoint (acrossB x) (lower t) := by
    rw [disjoint_left]
    simp [acrossB,lower,A,L]
  rw [slots,card_union_of_disjoint d,acrossB_size ht,lower_size,add_comm]

lemma last_size (x : Fin (2*t)) : (slots (.inr (.inr x) : Points t)).card = 2*t+2 := upper_size

lemma bounds (ht : 3 ≤ t) (p : Points t) : 0 < (slots p).card ∧ (slots p).card < 4*t+2 := by
  rcases p with x | (x|x)
  · rw [first_size ht]; omega
  · rw [second_size ht]; omega
  · rw [last_size]; omega

lemma no_loop (p : Points t) : p ∉ slots p := by
  rcases p with x | (x|x) <;> simp [slots,acrossA,acrossB,upper,lower,A,B,L]

lemma symmetric {p q : Points t} (h : q ∈ slots p) : p ∈ slots q := by
  rcases p with x | (x|x) <;> rcases q with y | (y|y) <;>
    simp [slots,acrossA,acrossB,upper,lower,A,B,L] at h ⊢
  · obtain ⟨k,hk,rfl⟩ := h
    exact ⟨k,hk,add_sub_cancel_right _ _⟩
  · obtain ⟨k,hk,rfl⟩ := h
    exact ⟨k,hk,sub_add_cancel _ _⟩

lemma balance (ht : 3 ≤ t) : Balanced (4*t+2) (slots (t := t)) marks := by
  apply balanced_symmetric (fun _ _ e => symmetric e) _ (fun p => (bounds ht p).2)
  intro p q h
  have h' := symmetric h
  rcases p with x | (x|x) <;> rcases q with y | (y|y) <;>
    simp only [first_size ht,second_size ht,last_size,marks] <;>
    simp [slots,acrossA,acrossB,upper,lower,A,B,L] at h h' ⊢ <;>
    simp_all <;> omega

lemma build (ht : 3 ≤ t) (p : Points t) :
    Template (4*t+2) (slots p).card (marks p).card (cost p) := by
  rcases p with x | (x|x)
  · rw [first_size ht,marks,acrossA_size ht,cost]
    apply Template.single (by rw [Nat.even_iff]; omega) <;> omega
  · rw [second_size ht,marks,card_empty,cost]
    apply Template.regular (by rw [Nat.even_iff]; omega) <;> omega
  · rw [last_size,marks,card_empty,cost]
    apply Template.regular (by rw [Nat.even_iff]; omega) <;> omega

lemma connected (ht : 3 ≤ t) {G : Type} (a : Points t → G)
    (step : ∀ p q, q ∈ slots p → a p = a q) (p q : Points t) : a p = a q := by
  let z : Fin (2*t) := ⟨0, by omega⟩
  have common (i : Points t) : a i = a (L z) := by
    rcases i with x | (x|x)
    · exact step _ _ (mem_union_right _ (mem_image_of_mem _ (mem_univ z)))
    · exact step _ _ (mem_union_right _ (mem_image_of_mem _ (mem_univ z)))
    · refine (step _ (A 0) ?_).trans (step _ _ ?_)
      · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  exact (common p).trans (common q).symm

def plan (ht : 3 ≤ t) : Plan (4*t+2) (Points t) where
  positive := by omega
  points := by simp [Points,Side]; omega
  slots := slots
  marks := marks
  save := cost
  live := univ
  noLoop := no_loop
  inside := by
    rintro (x|(x|x))
    · exact subset_union_left
    · exact empty_subset _
    · exact empty_subset _
  build := build ht
  balance := balance ht
  supported p _ := card_pos.mp (bounds ht p).1
  reciprocal _ _ _ h := ⟨mem_univ _,symmetric h⟩
  deficient := by simp
  connected := by
    intro G a k p _ q _
    exact connected ht a (fun i j => k i (mem_univ _) j) p q

theorem realize (ht : 3 ≤ t) :
    Realizes (4*t+2) (edgeRanks (4*t+2) (∑ p : Points t, cost p)) (4*(t+1)^2) := by
  refine (plan ht).realize ⟨A 0,mem_univ _⟩ rfl ?_
  change (∑ p : Points t, (slots p).card) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp_rw [first_size ht,second_size ht,last_size]
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,ZMod.card]
  ring

end Mixed
end
end TorsionRealization.Binary
