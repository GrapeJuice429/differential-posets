import TowerDeficit

/-!
# The lower subgroup fixes its exceptional block pointwise

A translation at any other block can remove that entire block from
the fixed set without changing the remaining blocks. If every element
has a fixed point, all of them must therefore fix the exceptional block.
-/

noncomputable section
namespace Critical.Descent
open Gaetz Finset
open scoped Classical
variable {H : Type} [Group H] [Fintype H] {m : ℕ}

omit [Fintype H] in
theorem kill_fixed {i : Fin m} {a : H} {w : Wreath H m} (ha : a ≠ 1) (hi : fixes w i)
    (j : Fin m) : fixes (translated i a * w) j ↔ fixes w j ∧ j ≠ i := by
  have hl : (translated i a * w).left j = (if j = i then a else 1) * w.left j := by
    rw [SemidirectProduct.mul_left,translated_right,map_one,Pi.mul_apply,translated_left]
    rfl
  rw [fixes,hl,SemidirectProduct.mul_right,translated_right,one_mul]
  by_cases h : j = i
  · subst j
    simp [hi.2,ha]
  simp [h,fixes]

theorem remove_fixed {J : Subgroup (Wreath H m)} {j : Fin m} (hr : 2 ≤ Fintype.card H)
    (h : ∀ i, i ≠ j → part J i = ⊤) (s : Finset (Fin m)) (hs : j ∉ s)
    (w : Wreath H m) (hw : w ∈ J) :
    ∃ v ∈ J, ∀ i, fixes v i ↔ fixes w i ∧ i ∉ s := by
  obtain ⟨a,_,ha⟩ := exists_mem_ne
    (show 1 < (univ : Finset H).card by rwa [card_univ]) 1
  induction s using Finset.induction_on with
  | empty => exact ⟨w,hw,by simp⟩
  | insert x s _ ih =>
    obtain ⟨hx,hs⟩ := not_or.mp (mt mem_insert.mpr hs)
    obtain ⟨v,hv,he⟩ := ih hs
    by_cases hf : fixes v x
    · have ham : a ∈ part J x := by rw [h x (Ne.symm hx)]; trivial
      refine ⟨_,J.mul_mem (show translated x a ∈ J from ham) hv,fun i => ?_⟩
      rw [kill_fixed ha hf,he,mem_insert]
      tauto
    · refine ⟨v,hv,fun i => ?_⟩
      by_cases e : i = x
      · simp [e,hf]
      simp [he,e]

theorem fixes_pivot (J : Subgroup (Wreath H (m+1))) (hr : 2 ≤ Fintype.card H)
    (hn : Nat.card {w : J // supportCount w.val = Fintype.card H} = m*(Fintype.card H - 1))
    (hp : ∀ w ∈ J, 0 < fixedCount w) :
    ∃ j, Nat.card (part J j) = 1 ∧ (∀ i, i ≠ j → part J i = ⊤) ∧
      ∀ w ∈ J, fixes w j := by
  obtain ⟨j,hj,good⟩ := exceptional J hr hn
  refine ⟨j,hj,good,?_⟩
  intro w hw
  obtain ⟨v,hv,h⟩ := remove_fixed hr good (univ.erase j) (notMem_erase _ _) w hw
  obtain ⟨⟨⟨i,a⟩,hi⟩⟩ := (Nat.card_pos_iff.mp (hp v hv)).1
  obtain ⟨hw',hij⟩ := (h i).mp ((coordinate_fixed _ i a).mp hi)
  simp only [mem_erase,mem_univ,and_true,not_not] at hij
  rwa [← hij]

open Equiv

omit [Fintype H] in
theorem conjugation_action (v w : Wreath H m) (p : Fin m × H) :
    coordinatePerm (MulAut.conj v w) (coordinatePerm v p) = coordinatePerm v (coordinatePerm w p) := by
  change coordinateHom H m (v*w*v⁻¹) (coordinateHom H m v p) =
    coordinateHom H m v (coordinateHom H m w p)
  rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply]

omit [Fintype H] in
theorem fixedCount_conj (v w : Wreath H m) : fixedCount (MulAut.conj v w) = fixedCount w := by
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (coordinatePerm v)
  intro p
  rw [conjugation_action,(coordinatePerm v).injective.eq_iff]

def bringLast (H : Type) [Group H] {n : ℕ} (j : Fin (n+1)) : Wreath H (n+1) :=
  SemidirectProduct.inr (swap j (Fin.last n))

omit [Fintype H] in
theorem to_last {w : Wreath H (m+1)} {j : Fin (m+1)} (h : fixes w j) :
    fixes (MulAut.conj (bringLast H j) w) (Fin.last m) := by
  have e := conjugation_action (bringLast H j) w (j,1)
  rw [(coordinate_fixed _ _ _).mpr h] at e
  have ev : coordinatePerm (bringLast H j) (j,1) = (Fin.last m,1) := by
    change (swap j (Fin.last m) j,(1 : H)*1) = _
    simp
  rw [ev] at e
  exact (coordinate_fixed _ _ _).mp e

end Critical.Descent
