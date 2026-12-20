import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Colors on the nonzero differences of a finite field

A color is a multiplicative coset of the group H. The value of color
at zero is unused. Representatives for H modulo sign are selected by
a finite ordering, without imposing an order on the field.
-/

noncomputable section
namespace TorsionRealization.Design
open Finset
open scoped Classical

structure Palette (F C : Type) [Field F] [Fintype F] [Fintype C] where
  H : Finset F
  color : F → C
  one : 1 ∈ H
  nz : ∀ x ∈ H, x ≠ 0
  neg : ∀ x ∈ H, -x ∈ H
  distinct : ∀ x ∈ H, x ≠ -x
  size : Fintype.card C * H.card + 1 = Fintype.card F
  same : ∀ x y, x ≠ 0 → y ≠ 0 → (color x = color y ↔ ∃ h ∈ H, x = h*y)

namespace Palette
variable {F C : Type} [Field F] [Fintype F] [Fintype C] (P : Palette F C)
    {x y a b : F}

def scales : Finset F :=
  P.H.filter fun x => Fintype.equivFin F x < Fintype.equivFin F (-x)

@[simp] theorem mem_scales : x ∈ P.scales ↔
    x ∈ P.H ∧ Fintype.equivFin F x < Fintype.equivFin F (-x) := mem_filter

theorem neg_or (hx : x ∈ P.H) : x ∈ P.scales ∨ -x ∈ P.scales := by
  have he : Fintype.equivFin F x ≠ Fintype.equivFin F (-x) :=
    fun h => P.distinct _ hx ((Fintype.equivFin F).injective h)
  rcases lt_or_gt_of_ne he with h|h
  · exact Or.inl (P.mem_scales.mpr ⟨hx,h⟩)
  exact Or.inr (P.mem_scales.mpr ⟨P.neg _ hx,by rwa [neg_neg]⟩)

theorem not_opposite (ha : a ∈ P.scales) (hb : b ∈ P.scales) : a ≠ -b := by
  intro h
  have hh := (P.mem_scales.mp ha).2
  rw [h,neg_neg] at hh
  exact hh.not_ge (P.mem_scales.mp hb).2.le

theorem scale_ne_zero (ha : a ∈ P.scales) : a ≠ 0 := P.nz _ (P.mem_scales.mp ha).1

theorem count_scales : 2 * P.scales.card = P.H.card := by
  have he : P.scales ∪ P.scales.image Neg.neg = P.H := by
    ext x
    rw [mem_union,mem_image]
    constructor
    · rintro (h|⟨y,hy,rfl⟩)
      · exact (P.mem_scales.mp h).1
      exact P.neg _ (P.mem_scales.mp hy).1
    intro h
    rcases P.neg_or h with hx|hx
    · exact Or.inl hx
    exact Or.inr ⟨-x,hx,neg_neg _⟩
  have hd : Disjoint P.scales (P.scales.image Neg.neg) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hy,he⟩ := mem_image.mp hy
    exact P.not_opposite hx hy he.symm
  have hh := congrArg Finset.card he
  rw [card_union_of_disjoint hd,card_image_of_injective _ neg_injective,← two_mul] at hh
  exact hh

theorem size_eq : 2 * (P.scales.card * Fintype.card C) = Fintype.card F - 1 := by
  rw [← mul_assoc,P.count_scales,mul_comm,← P.size,Nat.add_sub_cancel]

theorem same_scale (ha : a ∈ P.H) (x : F) : P.color (a*x) = P.color x := by
  by_cases hx : x = 0
  · rw [hx,mul_zero]
  exact (P.same _ _ (mul_ne_zero (P.nz _ ha) hx) hx).mpr ⟨a,ha,rfl⟩

@[simp] theorem color_neg (x : F) : P.color (-x) = P.color x := by
  simpa using P.same_scale (P.neg _ P.one) x

theorem color_swap (x y : F) : P.color (x-y) = P.color (y-x) := by
  rw [← P.color_neg (x-y),neg_sub]

theorem same_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    P.color x = P.color y ↔ ∃ h ∈ P.scales, x = h*y ∨ x = -(h*y) := by
  constructor
  · intro e
    obtain ⟨h,hh,rfl⟩ := (P.same _ _ hx hy).mp e
    rcases P.neg_or hh with hp|hp
    · exact ⟨_,hp,Or.inl rfl⟩
    exact ⟨_,hp,Or.inr (by rw [neg_mul,neg_neg])⟩
  rintro ⟨h,hh,rfl|rfl⟩
  · exact P.same_scale (P.mem_scales.mp hh).1 _
  rw [P.color_neg,P.same_scale (P.mem_scales.mp hh).1]

theorem scale_unique (ha : a ∈ P.scales) (hb : b ∈ P.scales) (hx : x ≠ 0)
    (h : a*x = b*x ∨ a*x = -(b*x)) : a = b := by
  rcases h with h|h
  · exact mul_right_cancel₀ hx h
  rw [← neg_mul] at h
  exact (P.not_opposite ha hb (mul_right_cancel₀ hx h)).elim

end Palette
end TorsionRealization.Design
