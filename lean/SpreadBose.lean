import SpreadQuotient

/-!
# Both index congruences for the shifted midpoint construction

Three copies of a cyclic set of odd cardinality carry a Steiner system.
The vertical triples have constant first coordinate. Two distinct points
in one layer use their midpoint in the next layer.
-/
namespace TorsionRealization
namespace Bose
open Midpoint Skolem
noncomputable section
variable {n : ℕ} [NeZero n] (hn : Odd n)

abbrev Points (n : ℕ) := ZMod n × Fin 3

def op (hn : Odd n) (a b : Points n) : Points n :=
  if a.1 = b.1 then (a.1,0-a.2-b.2)
  else if a.2 = b.2 then (mid hn a.1 b.1,a.2+1)
  else if b.2 = a.2+1 then (b.1+b.1-a.1,a.2)
  else (a.1+a.1-b.1,b.2)

lemma vertical (x : ZMod n) (i j : Fin 3) :
    op hn (x,i) (x,j) = (x,0-i-j) := if_pos rfl

variable {x y : ZMod n}

lemma horizontal (h : x ≠ y) (i : Fin 3) :
    op hn (x,i) (y,i) = (mid hn x y,i+1) := by simp [op,h]

lemma next (h : x ≠ y) (i : Fin 3) :
    op hn (x,i) (y,i+1) = (y+y-x,i) := by simp [op,h,Ne.symm (next_ne i)]

lemma previous (h : x ≠ y) (i : Fin 3) :
    op hn (x,i+1) (y,i) = (x+x-y,i) := by simp [op,h,next_ne i,twice_ne i]

theorem comm (a b : Points n) : op hn a b = op hn b a := by
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  by_cases h : x=y
  · subst y
    rw [vertical,vertical,show 0-i-j = 0-j-i from
      (by decide : ∀ i j : Fin 3, 0-i-j = 0-j-i) i j]
  rcases trichotomy i j with e|e|e
  · subst j
    rw [horizontal hn h,horizontal hn (Ne.symm h)]
    simp [mid,add_comm]
  · subst j
    rw [next hn h,previous hn (Ne.symm h)]
  subst i
  rw [previous hn h,next hn (Ne.symm h)]

theorem cancel (a b : Points n) : op hn a (op hn a b) = b := by
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  by_cases h : x=y
  · subst y
    rw [vertical,vertical,show 0-i-(0-i-j) = j from
      (by decide : ∀ i j : Fin 3, 0-i-(0-i-j) = j) i j]
  rcases trichotomy i j with e|e|e
  · subst j
    have z : x ≠ mid hn x y := by
      intro he
      have f := sum_mid hn x y
      rw [← he] at f
      exact h (add_left_cancel f)
    rw [horizontal hn h,next hn z,sum_mid,add_sub_cancel_left]
  · subst j
    have z : x ≠ y+y-x := by
      intro he
      have f : x+x=y+y := (eq_sub_iff_add_eq.mp he)
      exact h (Round.double_inj hn f)
    rw [next hn h,horizontal hn z,mid_reflect]
  subst i
  have z : x ≠ x+x-y := by
    intro he
    exact h (add_left_cancel (eq_sub_iff_add_eq.mp he).symm)
  rw [previous hn h,previous hn z,sub_sub_cancel]

def system (hn : Odd n) : Steiner (Points n) where
  op := op hn
  idem := by
    rintro ⟨x,i⟩
    rw [vertical,show 0-i-i = i from (by decide : ∀ i : Fin 3, 0-i-i = i) i]
  comm := comm hn
  cancel := cancel hn

theorem six_three (m : ℕ) : Nonempty (Steiner (ZMod (6*m+3))) := by
  let s := system (n := 2*m+1) (by rw [Nat.odd_iff]; omega)
  let e := Fintype.equivOfCardEq (α := ZMod (6*m+3)) (β := Points (2*m+1))
    (by rw [ZMod.card,Fintype.card_prod,ZMod.card,Fintype.card_fin]; omega)
  exact ⟨⟨fun x y => e.symm (s.op (e x) (e y)),
    fun x => by dsimp only; rw [s.idem,e.symm_apply_apply],
    fun x y => by dsimp only; rw [s.comm],
    fun x y => by dsimp only; rw [e.apply_symm_apply,s.cancel,e.symm_apply_apply]⟩⟩

theorem admissible (t : ℕ) (ok : t % 6 = 1 ∨ t % 6 = 3) :
    Nonempty (Steiner (ZMod t)) := by
  rcases ok with o|o
  · by_cases h : t=1
    · subst t
      exact ⟨⟨fun x _ => x,fun _ => rfl,fun _ _ => Subsingleton.elim _ _,
        fun _ _ => Subsingleton.elim _ _⟩⟩
    have e : t = 6*(t/6)+1 := by omega
    exact e.symm ▸ Core.Pack.six_one (t/6) (by omega)
  have e : t = 6*(t/6)+3 := by omega
  exact e.symm ▸ six_three (t/6)

end
end Bose

namespace Core.Lines
open Direct

theorem glue_admissible {A : Type} [AddCommGroup A] [Fintype A]
    {k t : ℕ} (e : Two A ≃+ (Fin (2*k) → ZMod 2)) (ha : 3 ≤ Fintype.card A)
    (ht : Fintype.card A < t) (odd : Odd t)
    (ok : 3 ∣ Fintype.card A → t % 6 = 1 ∨ t % 6 = 3) :
    Glued A (Fintype.card A * (t-1)) t := by
  letI : NeZero t := ⟨by omega⟩
  exact glue_midpoint e ha ht odd (fun h => Bose.admissible t (ok h))

end Core.Lines
end TorsionRealization
