import BlocksEdges
import Mathlib.Data.ZMod.Basic

/-!
# A cyclic one-factorization and a connectivity certificate

Points are the elements of ℤ/n plus infinity. Use the sum of the
endpoints as color. The edge from infinity to x has color 2x.
Two consecutive colors already connect the entire point set.
-/
namespace TorsionRealization.Round
open Finset Graph
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev Point (n : ℕ) := Option (ZMod n)

def color : Point n → Point n → ZMod n
  | none, none => 0
  | none, some x => x+x
  | some x, none => x+x
  | some x, some y => x+y

lemma comm (p q : Point n) : color p q = color q p := by
  cases p <;> cases q <;> simp [color,add_comm]

lemma double_inj (hn : Odd n) {x y : ZMod n} (e : x + x = y + y) : x = y := by
  have h : (x-y)+(x-y) = 0 := by rw [sub_add_sub_comm,e,sub_self]
  exact sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hn).mp h)

lemma injective (hn : Odd n) (p : Point n) :
    Function.Injective (fun q : {q : Point n // q ≠ p} => color p q) := by
  rintro ⟨q,hq⟩ ⟨t,ht⟩ e
  apply Subtype.ext
  change color p q = color p t at e
  change q = t
  cases p <;> cases q <;> cases t <;> simp [color] at e hq ht ⊢
  · exact double_inj hn e
  · exact (ht e.symm).elim
  · exact (hq e).elim
  · exact e

variable [NeZero n]

def atPoint (hn : Odd n) (p : Point n) : {q : Point n // q ≠ p} ≃ ZMod n :=
  Equiv.ofBijective _ <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective hn p,by simp [Fintype.card_subtype_compl, Point]⟩

lemma find (hn : Odd n) (p : Point n) (j : ZMod n) :
    ∃ q, q ≠ p ∧ color p q = j := by
  obtain ⟨q,hq⟩ := (atPoint hn p).surjective j
  exact ⟨q,q.2,hq⟩

theorem connected {B : Type} (j : ZMod n) (f : Point n → B)
    (h : ∀ p q, p ≠ q → color p q = j ∨ color p q = j+1 → f p = f q)
    (hn : Odd n) (p q : Point n) : f p = f q := by
  have ref (k : ZMod n) (hk : k = j ∨ k = j+1) (x : ZMod n) :
      f (some x) = f (some (k-x)) := by
    by_cases he : some x = some (k-x)
    · rw [he]
    apply h _ _ he
    simpa only [color,add_sub_cancel] using
      (show x + (k-x) = j ∨ x + (k-x) = j+1 by rwa [add_sub_cancel])
  have next (x : ZMod n) : f (some x) = f (some (x+1)) := by
    have k := (ref _ (.inl rfl) x).trans (ref _ (.inr rfl) (j-x))
    rwa [show j+1-(j-x) = x+1 by abel] at k
  have step (m : ℕ) : f (some (m : ZMod n)) = f (some 0) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,← next,ih]
  have all (x : ZMod n) : f (some x) = f (some 0) := by
    simpa only [ZMod.natCast_zmod_val] using step x.val
  have same (w : Point n) : f w = f (some 0) := by
    cases w with
    | some x => exact all x
    | none =>
      obtain ⟨w,hw,eq⟩ := find hn none j
      cases w with
      | none => contradiction
      | some x => exact (h _ _ hw.symm (Or.inl eq)).trans (all x)
  exact (same p).trans (same q).symm

omit [NeZero n] in
/-- The value on an unordered edge for any palette. -/
def paint {A : Type} [Zero A] (f : ZMod n → A) : Line (Point n) → A :=
  Sum.elim (Sym2.lift ⟨fun p q => if p = q then 0 else f (color p q),
    by intro p q; simp only [comm p q, eq_comm (a := p) (b := q)]⟩) (fun _ => 0)

section
variable {A : Type} [Zero A] (f : ZMod n → A)

omit [NeZero n] in
@[simp] lemma paint_tip (p : Point n) : paint f (tip p) = 0 := rfl

omit [NeZero n] in
@[simp] lemma paint_loop (p : Point n) : paint f (edge p p) = 0 := by
  simp [paint,edge]

omit [NeZero n] in
lemma paint_edge {p q : Point n} (h : p ≠ q) : paint f (edge p q) = f (color p q) := by
  simp [paint, edge,h]

lemma painted (hn : Odd n) (p : Point n) (a : A) (ha : a ≠ 0) :
    hits (fun i : fan p => paint f i = a) = hits (fun j => f j = a) := by
  rw [count_fan p (a := fun i => paint f i = a) (by simp [Ne.symm ha]) (by simp [Ne.symm ha])]
  have turn := hits.equiv (atPoint hn p)
    (p := fun q => paint f (edge p q) = a) (q := fun j => f j = a)
    (fun q => by dsimp only; rw [paint_edge f q.2.symm]; rfl)
  refine Eq.trans ?_ turn
  congr 1
  exact Subsingleton.elim _ _

end
end
end TorsionRealization.Round
