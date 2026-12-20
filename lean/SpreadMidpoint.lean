import SpreadShifts
import BlocksMidpoint
import BlocksSkolem

/-!
# The shifted midpoint construction of §2.4

For the repeated nonconstant label pattern we specify the unique label
as the midpoint. For three distinct labels we prefer the last label of
an ordered row of the given partition. Thus each shift d uses indices
x, x+d, x+d/2 in that row. A Steiner triple system is needed only for
the nonzero constant triples.
-/

namespace TorsionRealization.Core.Pack
open Midpoint
open scoped Classical
noncomputable section

variable {A I : Type} [AddCommGroup A] (p : Pack A I)

/-- Among labels occurring once, prefer the final entry of a packed row. -/
def preferred (a b c w : A) : Prop :=
  once a b c w ∧ ∃ i, p.val i 2 = w

def target (a b c : A) : A :=
  if h : ∃ w, p.preferred a b c w then h.choose else apex a b c

lemma target_left (a b c : A) : p.target a b c = p.target b a c := by
  have he : p.preferred a b c = p.preferred b a c := by
    funext w
    apply propext
    unfold preferred once
    tauto
  rw [target,target,he,Midpoint.first a b c]

lemma target_right (a b c : A) : p.target a b c = p.target a c b := by
  have he : p.preferred a b c = p.preferred a c b := by
    funext w
    apply propext
    unfold preferred once
    tauto
  rw [target,target,he,last a b c]

lemma target_once (a b c : A) (h : ¬ (a = b ∧ b = c)) : once a b c (p.target a b c) := by
  unfold target
  split
  · exact Exists.choose_spec ‹∃ w, p.preferred a b c w› |>.1
  · exact chosen a b c h

lemma target_pack (i : I) :
    p.target (p.val i 0) (p.val i 1) (p.val i 2) = p.val i 2 := by
  have left (k : I) : p.val k 2 ≠ p.val i 0 := by
    intro h
    exact (by decide : (2 : Fin 3) ≠ 0) (p.unique (p.first i) h rfl).2
  have right (k : I) : p.val k 2 ≠ p.val i 1 := by
    intro h
    exact (by decide : (2 : Fin 3) ≠ 1) (p.unique (p.second i) h rfl).2
  have h : ∃ w, p.preferred (p.val i 0) (p.val i 1) (p.val i 2) w :=
    ⟨p.val i 2,Or.inr (Or.inr ⟨rfl,left _,right _⟩),i,rfl⟩
  rw [target,dif_pos h]
  obtain ⟨k,hk⟩ := h.choose_spec.2
  rcases h.choose_spec.1 with e|e|e
  · exact (left k (hk.trans e.1)).elim
  · exact (right k (hk.trans e.1)).elim
  exact e.1

variable {t : ℕ} [NeZero t] (ht : Odd t) [Fintype A]

/-- When 3 does not divide the order, the only constant triple is zero.
It has no transversal and requires only the diagonal and cancellation laws. -/
structure ConstantRule (A : Type) [Fintype A] (t : ℕ) where
  op : ZMod t → ZMod t → ZMod t
  diag : ∀ x, op x x = x
  commute : 3 ∣ Fintype.card A → ∀ x y, op x y = op y x
  undo : ∀ x y, op x (op x y) = y

def constantRule (h : 3 ∣ Fintype.card A → Nonempty (Steiner (ZMod t))) :
    ConstantRule A t := by
  by_cases he : 3 ∣ Fintype.card A
  · let d := (h he).some
    exact ⟨d.op,d.idem,fun _ => d.comm,d.cancel⟩
  exact ⟨fun _ y => y,fun _ => rfl,fun h => (he h).elim,fun _ _ => rfl⟩

variable (u : ConstantRule A t)

def slot (a b c : A) (x y : ZMod t) : ZMod t :=
  if a = b ∧ b = c then u.op x y
  else if p.target a b c = a then x+x-y
  else if p.target a b c = b then y+y-x
  else mid ht x y

lemma slot_diag (a b c : A) (x : ZMod t) : p.slot ht u a b c x x = x := by
  simp [slot,mid_double,u.diag]

lemma slot_comm (a b : A) (h : a ≠ 0 ∨ b ≠ 0) (x y : ZMod t) :
    p.slot ht u a b (-(a+b)) x y = p.slot ht u b a (-(b+a)) y x := by
  rw [add_comm b a]
  by_cases he : a = b ∧ b = -(a+b)
  · obtain ⟨rfl,e⟩ := he
    have d : 3 ∣ Fintype.card A := by
      by_contra hd
      exact (or_self_iff.mp h) (constant_zero hd e)
    rw [slot,slot,if_pos ⟨rfl,e⟩,if_pos ⟨rfl,e⟩,u.commute d]
  have hf : ¬(b = a ∧ a = -(a+b)) := fun e => he ⟨e.1.symm,e.1.trans e.2⟩
  rw [slot,slot,if_neg he,if_neg hf,← p.target_left a b (-(a+b))]
  rcases p.target_once a b _ he with e|e|e
  · rw [if_pos e.1,if_neg e.2.1,if_pos e.1]
  · rw [if_neg e.2.1,if_pos e.1,if_pos e.1]
  · simp only [if_neg e.2.1,if_neg e.2.2,mid,add_comm x y]

lemma slot_cancel (a b c : A) (x y : ZMod t) :
    p.slot ht u a c b x (p.slot ht u a b c x y) = y := by
  by_cases h : a=b ∧ b=c
  · obtain ⟨rfl,rfl⟩ := h
    simp [slot,u.undo]
  have hb : ¬ (a=c ∧ c=b) := fun e => h ⟨e.1.trans e.2,e.2.symm⟩
  rw [slot,slot,if_neg h,if_neg hb,← p.target_right a b c]
  rcases p.target_once a b c h with e|e|e
  · simp only [if_pos e.1,sub_sub_cancel]
  · simp only [if_neg e.2.1,if_pos e.1,if_neg e.2.2,mid_reflect]
  · simp only [if_neg e.2.1,if_neg e.2.2,if_pos e.1,sum_mid,add_sub_cancel_left]

def mixed : Rule A (ZMod t) where
  op a b := p.slot ht u a b (-(a+b))
  idem a b := p.slot_diag ht u _ _ _
  comm := p.slot_comm ht u
  cancel a b x y := by
    rw [show -(a + -(a+b)) = b by abel]
    exact p.slot_cancel ht u _ _ _ x y

lemma shift_midpoint (i : I) (x d : ZMod t) :
    (p.mixed ht u).op (p.val i 0) (p.val i 1) x (x+d) = x + mid ht 0 d := by
  have ab : p.val i 0 ≠ p.val i 1 := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (p.unique (p.second i) h rfl).2
  have ca : p.val i 2 ≠ p.val i 0 := by
    intro h
    exact (by decide : (2 : Fin 3) ≠ 0) (p.unique (p.first i) h rfl).2
  have cb : p.val i 2 ≠ p.val i 1 := by
    intro h
    exact (by decide : (2 : Fin 3) ≠ 1) (p.unique (p.second i) h rfl).2
  change p.slot ht u _ _ _ _ _ = _
  rw [← p.third,slot,if_neg (fun h => ab h.1),p.target_pack,if_neg ca,if_neg cb]
  apply Round.double_inj ht
  rw [sum_mid,add_add_add_comm x _ x _,sum_mid,zero_add,add_assoc]

def midpointSpread (O : Finset (ZMod t)) (h : 0 ∉ O) :
    Spread (p.mixed ht u) O (I × ZMod t) :=
  p.spread _ (mid ht 0) (p.shift_midpoint ht u) O h

/-- The only Steiner system needed for the progression in §2.4. -/
theorem six_one (m : ℕ) (hm : 0 < m) : Nonempty (Steiner (ZMod (6*m+1))) := by
  obtain ⟨X,fin,hx,⟨s⟩⟩ := Skolem.exists_of_six m hm
  let e := Fintype.equivOfCardEq (α := ZMod (6*m+1)) (β := X) (by rw [ZMod.card,hx])
  exact ⟨⟨fun x y => e.symm (s.op (e x) (e y)),
    fun x => by dsimp only; rw [s.idem,e.symm_apply_apply],
    fun x y => by dsimp only; rw [s.comm],
    fun x y => by dsimp only; rw [e.apply_symm_apply,s.cancel,e.symm_apply_apply]⟩⟩

end
end TorsionRealization.Core.Pack
