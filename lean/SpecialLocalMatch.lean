import SpecialDefs

/-!
# Reserving disjoint cyclic matchings for the blank labels

Number both sign classes modulo their common size. In an exceptional star,
the apex has index zero and the other positive in mixed block i has index
i+1 (with i starting at zero). The negatives in that block have indices
2i and 2i+1. Every shift in the interval [2y+2,3y] avoids all these blocks.
-/
namespace TorsionRealization.Special
noncomputable section

variable {X Y O : Type} [Fintype X] [Fintype Y]

lemma hits_atMostOne {p : X → Prop} (h : hits p ≤ 1)
    {x z : X} (hx : p x) (hz : p z) : x = z := by
  have ne : hits p ≠ 0 := fun e => (hits.eq_zero.mp e x) hx
  exact (hits.eq_one.mp (show hits p = 1 by omega)).unique hx hz

structure Perfect (R : X → Y → Prop) : Prop where
  row : ∀ x, hits (R x) = 1
  col : ∀ z, hits (fun x => R x z) = 1

/-- Distinct shifts between any two numbered classes give pairwise
edge-disjoint perfect matchings. -/
theorem disjoint_matchings {q : ℕ} [NeZero q] (e : X ≃ Fin q) (f : Y ≃ Fin q)
    (a : O → Fin q) (inj : Function.Injective a) :
    (∀ o, Perfect (fun x z => e x + a o = f z)) ∧
    (∀ o p x z, e x + a o = f z → e x + a p = f z → o = p) := by
  refine ⟨fun o => ⟨?_,?_⟩,fun _ _ _ _ ho hp => inj (add_left_cancel (ho.trans hp.symm))⟩
  · intro x
    obtain ⟨z,hz⟩ := f.surjective (e x + a o)
    exact hits.eq_one.mpr ⟨z,hz.symm,fun _ h => f.injective (h.symm.trans hz.symm)⟩
  · intro z
    obtain ⟨x,hx⟩ := e.surjective (f z - a o)
    rw [eq_sub_iff_add_eq] at hx
    exact hits.eq_one.mpr ⟨x,hx,fun _ h => e.injective (add_right_cancel (h.trans hx.symm))⟩

namespace Cyclic
variable {y : ℕ}

private def pos (e : X ≃ Fin (2*y)) : Option (Fin (y+1) ⊕ X) → Fin (3*y+2)
  | none => 0
  | some (.inl i) => ⟨i.val + 1,by omega⟩
  | some (.inr x) => ⟨y + 2 + (e x).val,by omega⟩

private def neg (f : Y ≃ Fin y) : (Fin (y+1) × Bool) ⊕ Y → Fin (3*y+2)
  | .inl (i,false) => ⟨2*i.val,by omega⟩
  | .inl (i,true) => ⟨2*i.val + 1,by omega⟩
  | .inr z => ⟨2*y + 2 + (f z).val,by omega⟩

def positive (h : Fintype.card X = 2*y) : Option (Fin (y+1) ⊕ X) ≃ Fin (3*y+2) := by
  let e := Fintype.equivFinOfCardEq h
  apply Equiv.ofBijective (pos e)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,h]; omega⟩
  rintro (_|⟨i|x⟩) (_|⟨j|z⟩) he <;> have eq := congrArg Fin.val he <;>
    simp only [pos,Fin.val_zero] at eq <;> simp <;> try omega
  exact e.injective (Fin.ext (Nat.add_left_cancel eq))

def negative (h : Fintype.card Y = y) : (Fin (y+1) × Bool) ⊕ Y ≃ Fin (3*y+2) := by
  let f := Fintype.equivFinOfCardEq h
  apply Equiv.ofBijective (neg f)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,h]
    omega⟩
  rintro (⟨i,_|_⟩|x) (⟨j,_|_⟩|z) he <;> have eq := congrArg Fin.val he <;>
    simp only [neg] at eq <;> simp <;> try omega
  exact f.injective (Fin.ext (Nat.add_left_cancel eq))

lemma avoids (hX : Fintype.card X = 2*y) (hY : Fintype.card Y = y)
    (a : Fin (3*y+2)) (lo : 2*y+2 ≤ a.val) (hi : a.val ≤ 3*y)
    (i : Fin (y+1)) (x : Option (Fin (y+1) ⊕ X)) (z : (Fin (y+1) × Bool) ⊕ Y)
    (hx : x = none ∨ x = some (.inl i)) (hz : z = .inl (i,false) ∨ z = .inl (i,true)) :
    positive hX x + a ≠ negative hY z := by
  intro he
  have eq := congrArg Fin.val he
  rw [Fin.val_add_eq_ite] at eq
  have first : (positive hX x).val = 0 ∨ (positive hX x).val = i.val+1 :=
    hx.elim (fun e => e ▸ Or.inl rfl) (fun e => e ▸ Or.inr rfl)
  have second : (negative hY z).val = 2*i.val ∨ (negative hY z).val = 2*i.val+1 :=
    hz.elim (fun e => e ▸ Or.inl rfl) (fun e => e ▸ Or.inr rfl)
  split at eq <;> omega

end Cyclic
end
end TorsionRealization.Special
