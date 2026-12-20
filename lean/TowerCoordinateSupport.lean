import TowerUyarGraph

/-!
# Minimal supports in the standard wreath action

For a group of order r the permutation on each fixed block is a left
translation. Each block contributes either r fixed points or none.
Moving exactly r points is equivalent to being a nonidentity element
of one coordinate subgroup.
-/

noncomputable section
namespace Critical.Descent
open Gaetz
open scoped Classical

variable {H : Type} [Group H] {m : ℕ}

/-- The entire block with label j is fixed. -/
def fixes (w : Wreath H m) (j : Fin m) : Prop := w.right j = j ∧ w.left j = 1

theorem coordinate_fixed (w : Wreath H m) (j : Fin m) (a : H) :
    coordinatePerm w (j,a) = (j,a) ↔ fixes w j := by
  change (w.right j,w.left (w.right j) * a) = (j,a) ↔ _
  rw [Prod.mk.injEq,fixes]
  apply and_congr_right
  intro e
  rw [e,mul_eq_right]

def translated (j : Fin m) : H →* Wreath H m :=
  SemidirectProduct.inl.comp
    { toFun := fun a => Pi.mulSingle j a
      map_one' := Pi.mulSingle_one _
      map_mul' := Pi.mulSingle_mul (f := fun _ => H) j }

theorem translated_left (j : Fin m) (a : H) (i : Fin m) :
    (translated j a).left i = if i = j then a else 1 := by
  change (Pi.mulSingle j a : Fin m → H) i = _
  split
  · subst i; exact Pi.mulSingle_eq_same _ _
  · rename_i hi; exact Pi.mulSingle_eq_of_ne hi _

theorem translated_right (j : Fin m) (a : H) : (translated j a).right = 1 := rfl

theorem translated_fixes {j : Fin m} {a : H} (ha : a ≠ 1) (i : Fin m) :
    fixes (translated j a) i ↔ i ≠ j := by
  simp [fixes,translated_left,translated_right,ha]

theorem unique_coordinate {j k : Fin m} {a b : H} (ha : a ≠ 1)
    (e : translated j a = translated k b) : j = k ∧ a = b := by
  have h := congrArg (fun w : Wreath H m => w.left j) e
  dsimp only at h
  rw [translated_left,translated_left,if_pos rfl] at h
  split at h
  · exact ⟨by assumption,h⟩
  contradiction

variable [Fintype H]

def fixedCount (w : Wreath H m) := Nat.card {p : Fin m × H // coordinatePerm w p = p}

def supportCount (w : Wreath H m) := Nat.card {p : Fin m × H // coordinatePerm w p ≠ p}

theorem support_add_fixed (w : Wreath H m) :
    supportCount w + fixedCount w = m * Fintype.card H := by
  rw [supportCount,fixedCount,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,Nat.sub_add_cancel (Fintype.card_subtype_le _),Fintype.card_prod,
    Fintype.card_fin]

theorem support_eq (w : Wreath H m) :
    supportCount w = Nat.card {j : Fin m // ¬ fixes w j} * Fintype.card H := by
  rw [supportCount,← Nat.card_eq_fintype_card (α := H),← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (⟨p.val.1,fun h => p.property ((coordinate_fixed _ _ _).mpr h)⟩,p.val.2)
      invFun := fun p => ⟨(p.1.val,p.2),mt (coordinate_fixed _ _ _).mp p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem support_minimal (w : Wreath H m) : supportCount w = Fintype.card H ↔
    ∃ (j : Fin m) (a : H), a ≠ 1 ∧ w = translated j a := by
  rw [support_eq,mul_eq_right₀ (Fintype.card_pos (α := H)).ne',Nat.card_eq_fintype_card,
    Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨⟨j,hj⟩,hu⟩
    have good (i : Fin m) (hi : i ≠ j) : fixes w i := by
      by_contra h
      exact hi (congrArg Subtype.val (hu ⟨i,h⟩))
    have he : w.right j = j := by
      by_contra h
      exact h (w.right.injective (good _ h).1)
    refine ⟨j,w.left j,fun h => hj ⟨he,h⟩,?_⟩
    apply SemidirectProduct.ext
    · funext i
      rw [translated_left]
      split
      · subst i; rfl
      · exact (good _ (by assumption)).2
    · apply Equiv.ext
      intro i
      change w.right i = i
      by_cases h : i = j
      · rwa [h]
      exact (good _ h).1
  · rintro ⟨j,a,ha,rfl⟩
    refine ⟨⟨j,fun h => (translated_fixes ha j).mp h rfl⟩,?_⟩
    intro i
    exact Subtype.ext (by_contra fun h => i.property ((translated_fixes ha _).mpr h))

end Critical.Descent
