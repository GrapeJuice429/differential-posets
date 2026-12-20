import TorsionDual

/-!
# Descent from a generating group

A surjection lets us descend homomorphisms, bilinear forms, and isometries.
In particular a common generating group with identical pulled-back perfect
forms determines the relations automatically.
-/

namespace TorsionRealization
noncomputable section

open Function
variable {S G G' : Type*} [AddCommGroup S] [AddCommGroup G] [AddCommGroup G']

/-- Factor a homomorphism through a surjection. -/
def descend (p : S →+ G) (hp : Surjective p) (f : S →+ G')
    (h : ∀ x, p x = 0 → f x = 0) : G →+ G' :=
  p.liftOfRightInverse (surjInv hp) (rightInverse_surjInv hp) ⟨f, fun x hx => h x hx⟩

@[simp] theorem descend_apply (p : S →+ G) (hp : Surjective p) (f : S →+ G')
    (h : ∀ x, p x = 0 → f x = 0) (x : S) :
    descend p hp f h (p x) = f x :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The same construction for two surjections having the same kernel. -/
def commonEquiv (p : S →+ G) (hp : Surjective p) (q : S →+ G') (hq : Surjective q)
    (h : ∀ x, p x = 0 ↔ q x = 0) : G ≃+ G' :=
  AddEquiv.ofBijective (descend p hp q fun x => (h x).mp) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y
      obtain ⟨x, rfl⟩ := hp y
      rw [descend_apply]
      exact (h x).mpr
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨p x, descend_apply _ _ _ _ _⟩)

@[simp] theorem commonEquiv_apply (p : S →+ G) (hp : Surjective p) (q : S →+ G')
    (hq : Surjective q) (h : ∀ x, p x = 0 ↔ q x = 0) (x : S) :
    commonEquiv p hp q hq h (p x) = q x := descend_apply p hp q (fun a => (h a).mp) x

section Bilinear

variable (p : S →+ G) (hp : Surjective p) (b : S →+ S →+ QZ)
  (hs : ∀ x y, b x y = b y x) (hb : ∀ x, p x = 0 → ∀ y, b x y = 0)

/-- Descent in the left argument. -/
def descendLeft : G →+ S →+ QZ :=
  descend p hp b fun x hx => AddMonoidHom.ext (hb x hx)

@[simp] theorem descendLeft_apply (x y : S) :
    descendLeft p hp b hb (p x) y = b x y := by
  rw [descendLeft, descend_apply]

/-- Descent of a symmetric bilinear form, now in both arguments. -/
def descendForm : G →+ G →+ QZ :=
  (descend p hp (descendLeft p hp b hb).flip (by
    intro x hx
    ext z
    obtain ⟨y, rfl⟩ := hp z
    change descendLeft p hp b hb (p y) x = 0
    rw [descendLeft_apply, hs, hb x hx])).flip

@[simp] theorem descendForm_apply (x y : S) :
    descendForm p hp b hs hb (p x) (p y) = b x y := by
  simp [descendForm]

end Bilinear

/-- A pullback of a pairing along a homomorphism. -/
def pullForm (b : G →+ G →+ QZ) (p : S →+ G) : S →+ S →+ QZ :=
  (AddMonoidHom.compHom.flip p).comp (b.comp p)

@[simp] theorem pullForm_apply (b : G →+ G →+ QZ) (p : S →+ G) (x y : S) :
    pullForm b p x y = b (p x) (p y) := rfl

theorem Marked.detect_zero (X : Marked G) {x : G} (h : ∀ y, X.form x y = 0) : x = 0 :=
  (injective_iff_map_eq_zero _).1 X.perfect.1 x (AddMonoidHom.ext h)

section Common

variable (X : Marked G) (Y : Marked G')
  (p : S →+ G) (hp : Surjective p) (q : S →+ G') (hq : Surjective q)
  (hb : ∀ x y, Y.form (q x) (q y) = X.form (p x) (p y))

include hp hq hb in
theorem common_ker (x : S) : p x = 0 ↔ q x = 0 := by
  constructor
  · intro hx
    apply Y.detect_zero
    intro z
    obtain ⟨y, rfl⟩ := hq z
    rw [hb, hx, map_zero, AddMonoidHom.zero_apply]
  · intro hx
    apply X.detect_zero
    intro z
    obtain ⟨y, rfl⟩ := hp z
    rw [← hb, hx, map_zero, AddMonoidHom.zero_apply]

/-- Equal pairings on a common generating group give a marked isometry
provided the marked subgroups pull back to the same subgroup. -/
def commonIsometry (hH : ∀ x, q x ∈ Y.H ↔ p x ∈ X.H) : Isometry X Y where
  toAddEquiv := commonEquiv p hp q hq (common_ker X Y p hp q hq hb)
  pairing := by
    intro a b
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    rw [commonEquiv_apply, commonEquiv_apply, hb]
  marked := by
    intro a
    obtain ⟨x, rfl⟩ := hp a
    rw [commonEquiv_apply]
    exact hH x

@[simp] theorem commonIsometry_apply (hH : ∀ x, q x ∈ Y.H ↔ p x ∈ X.H) (x : S) :
    (commonIsometry X Y p hp q hq hb hH).toAddEquiv (p x) = q x :=
  commonEquiv_apply p hp q hq (common_ker X Y p hp q hq hb) x

end Common
end
end TorsionRealization
