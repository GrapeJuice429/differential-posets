import SpreadTotals

/-! # The shifted local star of the five examples with r = 64 -/
namespace TorsionRealization.Table64
open Finset Core
open scoped Classical
noncomputable section

abbrev A := ZMod 4 × ZMod 2
abbrev X := Ternary 2

/-- Two opposite pairs and the three nonzero involutions. -/
def labels : Fin 3 → Fin 3 → A :=
  ![![(1,0),(3,0),(0,0)], ![(1,1),(3,1),(0,0)], ![(0,1),(2,0),(2,1)]]

def pack : Pack A (Fin 3) where
  val := labels
  first := by decide
  second := by decide
  third := by decide
  cover := by
    unfold ExistsUnique
    decide

def d : X := ![0,1]
def O : Finset X := {d,-d}

lemma d_ne : d ≠ 0 := fun h => (by
  have e : (1:ZMod 3) = 0 := congrFun h 1
  exact one_ne_zero e)

lemma card_O : O.card = 2 := card_pair (by
  intro h
  have e : (1:ZMod 3) = -1 := congrFun h 1
  exact (by decide : (1:ZMod 3) ≠ -1) e)

lemma card_A : Fintype.card A = 8 := by rw [Fintype.card_prod,ZMod.card,ZMod.card]
lemma card_X : Fintype.card X = 9 := card_ternary 2

def scheme : Spread (A := A) (affine 2).rule O (Fin 3 × X) :=
  pack.affineSpread O (by simp [O,Ne.symm d_ne,d_ne])

lemma total : ∑ a : A, a = 0 :=
  product_total (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)

lemma local_size : (full (A := A) (affine 2).rule).card = 766 := by
  have h := full_size (A := A) (affine 2).rule (by rw [card_A]; decide)
  rw [card_A,card_X] at h
  omega

theorem star {V : Type} {S : Finset V} {a : V → A} (hs : S.card = 65)
    (hc : ∀ b, b ≠ 0 → hits (fun v : S => a v = b) = 9) :
    ∃ F, Local 64 S a F ∧ F.card = 766 ∧ ∀ v ∈ S, a v = 0 → reps F v = 28 := by
  have h : Fintype.card (Fin 3 × X) = 27 := by rw [Fintype.card_prod,Fintype.card_fin,card_X]
  obtain ⟨F,hF,card,out⟩ := scheme.realize (by rw [card_A]; decide) card_O.ge total
    (by rw [card_A,card_X] : 64 = _) (by rw [h]; decide) (by rw [card_O,card_A,card_X])
    hs (by rw [card_X]; exact hc)
  exact ⟨F,hF,card.trans local_size,fun _ e z => (out _ e z).trans (congrArg Nat.succ h)⟩

end
end TorsionRealization.Table64
