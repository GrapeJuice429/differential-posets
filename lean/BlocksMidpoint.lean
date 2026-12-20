import BlocksExplicit

/-!
# Midpoint transversal rules when 3 does not divide the label order

In each nonconstant label multiset select a label occurring once, and
place its index at the midpoint of the other two. The choice is made
on the multiplicity predicate, so it is symmetric in the three inputs.
When the two input labels vanish the operation is never used to form a
block. Returning the second index in that case retains cancellation.
-/
namespace TorsionRealization.Midpoint
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A]

def once (a b c w : A) : Prop :=
  (w = a ∧ w ≠ b ∧ w ≠ c) ∨ (w = b ∧ w ≠ a ∧ w ≠ c) ∨ (w = c ∧ w ≠ a ∧ w ≠ b)

def apex (a b c : A) : A := Classical.epsilon (once a b c)

lemma first (a b c : A) : apex a b c = apex b a c := by
  have h : once a b c = once b a c := by funext x; apply propext; unfold once; tauto
  rw [apex,apex,h]

lemma last (a b c : A) : apex a b c = apex a c b := by
  have h : once a b c = once a c b := by funext x; apply propext; unfold once; tauto
  rw [apex,apex,h]

lemma chosen (a b c : A) (h : ¬ (a=b ∧ b=c)) : once a b c (apex a b c) := by
  apply Classical.epsilon_spec
  by_cases ab : a = b
  · subst b
    have e : c ≠ a := fun he => h ⟨rfl,he.symm⟩
    exact ⟨c,.inr (.inr ⟨rfl,e,e⟩)⟩
  by_cases ac : a = c
  · subst c
    exact ⟨b,.inr (.inl ⟨rfl,Ne.symm ab,Ne.symm ab⟩)⟩
  exact ⟨a,.inl ⟨rfl,ab,ac⟩⟩

variable {n : ℕ} [NeZero n] (hn : Odd n)

def twice (hn : Odd n) : Equiv.Perm (ZMod n) :=
  Equiv.ofBijective (fun x => x+x)
    (Finite.injective_iff_bijective.mp fun _ _ h => Round.double_inj hn h)

def mid (hn : Odd n) (x y : ZMod n) := (twice hn).symm (x+y)

lemma sum_mid (x y : ZMod n) : mid hn x y + mid hn x y = x+y :=
  (twice hn).apply_symm_apply _

lemma mid_double (x : ZMod n) : mid hn x x = x :=
  (twice hn).symm_apply_apply x

lemma mid_reflect (x y : ZMod n) : mid hn x (y+y-x) = y := by
  rw [mid,add_sub_cancel]
  exact (twice hn).symm_apply_apply y

def index (hn : Odd n) (a b c : A) (x y : ZMod n) :=
  if a = b ∧ b = c then y
  else if apex a b c = a then x+x-y
  else if apex a b c = b then y+y-x
  else mid hn x y

lemma diag (a b c : A) (x : ZMod n) : index hn a b c x x = x := by
  simp [index,mid_double]

lemma symmetric {a b c : A} (h : ¬(a = b ∧ b = c)) (x y : ZMod n) :
    index hn a b c x y = index hn b a c y x := by
  have hb : ¬(b = a ∧ a = c) := fun e => h ⟨e.1.symm,e.1.trans e.2⟩
  rw [index,index,if_neg h,if_neg hb,← first a b c]
  rcases chosen a b c h with e|e|e
  · rw [if_pos e.1,if_neg e.2.1,if_pos e.1]
  · rw [if_neg e.2.1,if_pos e.1,if_pos e.1]
  · simp only [if_neg e.2.1,if_neg e.2.2,mid,add_comm x y]

lemma cancel (a b c : A) (x y : ZMod n) : index hn a c b x (index hn a b c x y) = y := by
  by_cases h : a=b ∧ b=c
  · simp [index,h.1,h.2]
  have hb : ¬ (a=c ∧ c=b) := fun e => h ⟨e.1.trans e.2,e.2.symm⟩
  rw [index,index,if_neg h,if_neg hb,← last a b c]
  rcases chosen a b c h with e|e|e
  · simp only [if_pos e.1,sub_sub_cancel]
  · simp only [if_neg e.2.1,if_pos e.1,if_neg e.2.2,mid_reflect]
  · simp only [if_neg e.2.1,if_neg e.2.2,if_pos e.1,sum_mid,add_sub_cancel_left]

lemma constant_zero [Fintype A] (hc : ¬3 ∣ Fintype.card A) {a : A}
    (he : a = -(a+a)) : a = 0 := by
  have h : (3:ℕ) • a = 0 := by
    change (2+1:ℕ) • a = 0
    rw [add_smul,one_smul,two_smul,add_comm]
    exact eq_neg_iff_add_eq_zero.mp he
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with e|e
  · have q : (1 : ℕ) • a = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (e ▸ dvd_refl _)
    simpa using q
  · exact (hc (e ▸ addOrderOf_dvd_card (x := a))).elim

def rule [Fintype A] (hn : Odd n) (hc : ¬3 ∣ Fintype.card A) : Rule A (ZMod n) where
  op a b := index hn a b (-(a+b))
  idem _ _ _ := diag _ _ _ _ _
  comm a b h x y := by
    have he : ¬(a = b ∧ b = -(a+b)) := by
      rintro ⟨rfl,e⟩
      exact h.elim (· (constant_zero hc e)) (· (constant_zero hc e))
    rw [add_comm b a]
    exact symmetric hn he x y
  cancel a b x y := by
    rw [show -(a + -(a+b)) = b by abel]
    exact cancel hn _ _ _ x y

end
end TorsionRealization.Midpoint
