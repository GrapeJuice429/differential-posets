import BlocksHalfLatin
import Mathlib.Data.Fintype.Option

/-!
# A Steiner triple system on 6m+1 points, for every positive m

This is Skolem's construction. A point is either infinity or a letter with
a level in ℤ/3. An equal-level pair determines its successor using a row
of the Latin square. Two consecutive levels use the inverse translation
unless the entry is diagonal. The diagonal is completed by vertical
triples on low letters and by triples through infinity on high letters.
-/
namespace TorsionRealization.Skolem
open scoped Classical
noncomputable section

abbrev Level := Fin 3
abbrev Space (Q : Type) := Option (Q × Level)
abbrev v {Q : Type} (x : Q) (i : Level) : Space Q := some (x,i)

lemma trichotomy : ∀ i j : Level, j = i ∨ j = i+1 ∨ i = j+1 := by decide
lemma twice : ∀ i : Level, i+1+1 = i-1 := by decide
lemma back : ∀ i : Level, i-1-1 = i+1 := by decide
lemma next_ne : ∀ i : Level, i+1 ≠ i := by decide
lemma twice_ne : ∀ i : Level, i ≠ i+1+1 := by decide

namespace Half
variable {Q : Type} (d : Half Q)

def companion (x : Q) (i : Level) : Space Q :=
  if d.low x then v (d.twin x) (i-1) else v (d.twin x) (i+1)

def horizontal (x y : Q) (i : Level) : Space Q :=
  if x = y then v x i else v (d.row x y) (i+1)

def forward (x y : Q) (i : Level) : Space Q :=
  if y = d.row x x then
    if d.low x then v x (i-1) else none
  else v ((d.row x).symm y) i

def op : Space Q → Space Q → Space Q
  | none, none => none
  | none, some (x,i) => d.companion x i
  | some (x,i), none => d.companion x i
  | some (x,i), some (y,j) =>
    if j = i then d.horizontal x y i else if j = i+1 then d.forward x y i else d.forward y x j

lemma eq_level (x y : Q) (i : Level) : d.op (v x i) (v y i) = d.horizontal x y i := by
  simp [op]

lemma up (x y : Q) (i : Level) : d.op (v x i) (v y (i+1)) = d.forward x y i := by
  simp [op]

lemma down (x y : Q) (i : Level) : d.op (v y (i+1)) (v x i) = d.forward x y i := by
  simp [op,(next_ne i).symm,twice_ne]

lemma down' (x y : Q) (i : Level) : d.op (v y i) (v x (i-1)) = d.forward x y (i-1) := by
  simpa using d.down x y (i-1)

lemma up' (x y : Q) (i : Level) : d.op (v x (i-1)) (v y i) = d.forward x y (i-1) := by
  simpa using d.up x y (i-1)

lemma idem (w : Space Q) : d.op w w = w := by
  rcases w with _|⟨x,i⟩
  · rfl
  · rw [eq_level]; simp [horizontal]

lemma symm (w z : Space Q) : d.op w z = d.op z w := by
  rcases w with _|⟨x,i⟩ <;> rcases z with _|⟨y,j⟩ <;> try rfl
  rcases trichotomy i j with rfl|rfl|rfl
  · rw [eq_level,eq_level]
    by_cases he : x = y
    · rw [he]
    rw [horizontal,horizontal, if_neg he, if_neg (Ne.symm he), d.comm]
  · rw [up,down]
  · rw [down,up]

lemma inf_left (x : Q) (i : Level) : d.op none (d.companion x i) = v x i := by
  by_cases h : d.low x
  · simp [companion,h,v,op,d.opposite,d.invol]
  · simp [companion,h,v,op,d.opposite,d.invol]

lemma inf_right (x : Q) (i : Level) : d.op (v x i) (d.companion x i) = none := by
  unfold companion
  split
  · rename_i h
    have nh : ¬d.low (d.twin x) := fun e => ((d.opposite _).mp e) h
    rw [down', forward, d.diagH _ nh, d.invol, if_pos rfl, if_neg nh]
  · rename_i h
    rw [up, forward, d.diagH _ h, if_pos rfl, if_neg h]

lemma horizontal_left (x y : Q) (i : Level) : d.op (v x i) (d.horizontal x y i) = v y i := by
  by_cases he : x = y
  · rw [he,horizontal,if_pos rfl,d.idem]
  rw [horizontal,if_neg he,up,forward,if_neg (fun e => Ne.symm he ((d.row x).injective e)),
    Equiv.symm_apply_apply]

lemma forward_left (x y : Q) (i : Level) : d.op (v x i) (d.forward x y i) = v y (i+1) := by
  unfold forward
  split
  · rename_i e
    subst y
    split
    · rename_i h
      rw [down',forward, d.diagL _ h, if_pos rfl, if_pos h,back]
    · rename_i h
      rw [d.diagH _ h]
      exact if_neg h
  · rename_i h
    have ne : x ≠ (d.row x).symm y := by
      intro e
      exact h ((congrArg (d.row x) e).trans ((d.row x).apply_symm_apply y)).symm
    rw [eq_level,horizontal,if_neg ne,Equiv.apply_symm_apply]

lemma forward_right (x y : Q) (i : Level) : d.op (v y (i+1)) (d.forward x y i) = v x i := by
  unfold forward
  split
  · rename_i e
    subst y
    split
    · rename_i h
      rw [d.diagL _ h, ← twice, up,forward, d.diagL _ h, if_pos rfl, if_pos h,
        add_sub_cancel_right]
    · rename_i h
      rw [d.diagH _ h]
      change d.companion _ _ = _
      rw [companion,if_pos ((d.opposite _).mpr h),d.invol,add_sub_cancel_right]
  · rename_i h
    let z := (d.row x).symm y
    have e : d.row z x = y := by rw [d.comm]; exact (d.row x).apply_symm_apply y
    have ne : y ≠ d.row z z := by
      intro he
      have hx := (d.row z).injective (e.trans he)
      rw [← hx] at he
      contradiction
    rw [down,forward,if_neg ne]
    exact congrArg (fun a => v a i) ((d.row z).symm_apply_eq.mpr e.symm)

lemma cancel (w z : Space Q) : d.op w (d.op w z) = z := by
  rcases w with _|⟨x,i⟩ <;> rcases z with _|⟨y,j⟩
  · rfl
  · exact d.inf_left y j
  · exact d.inf_right x i
  · rcases trichotomy i j with rfl|rfl|rfl
    · rw [eq_level,horizontal_left]
    · rw [up,forward_left]
    · rw [down,forward_right]

def sts : Steiner (Space Q) := ⟨d.op,d.idem,d.symm,d.cancel⟩

end Half

theorem exists_of_six (m : ℕ) (hm : 0 < m) :
    ∃ (X : Type) (_ : Fintype X), Fintype.card X = 6*m+1 ∧ Nonempty (Steiner X) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  refine ⟨Space (Alphabet m), inferInstance,?_,⟨(square m).sts⟩⟩
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

end
end TorsionRealization.Skolem
