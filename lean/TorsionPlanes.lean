import TorsionCyclic
import TorsionEncoding

/-!
# Marked models with one cyclic coordinate

The plane on two copies of `ZMod n` has numerator matrix
`[[0,1],[1,k]]` over denominator `n`, with the first factor marked.
At `k=0` this is the hyperbolic form. Reversing the sign of the standard
square-cyclic pairing gives the negative unit norm model.
-/

namespace TorsionRealization
noncomputable section
open Function

variable {G : Type*} [AddCommGroup G]

/-- Change the sign of a marked pairing. -/
def Marked.negate (X : Marked G) : Marked G where
  form := -X.form
  symm x y := congrArg Neg.neg (X.symm x y)
  perfect := by
    constructor
    · exact fun x y h => X.perfect.1 (neg_injective h)
    · intro χ
      obtain ⟨x, hx⟩ := X.perfect.2 (-χ)
      exact ⟨x, show -X.form x = χ by rw [hx, neg_neg]⟩
  H := X.H
  self_perp x := by
    change x ∈ X.H ↔ ∀ y : X.H, -X.form x y = 0
    simp only [neg_eq_zero]
    exact X.self_perp x

namespace RankOne

def form (n : ℕ) (k : ℤ) :
    ZMod n × ZMod n →+ ZMod n × ZMod n →+ QZ where
  toFun x := {
    toFun y := zchar n (x.1 * y.2 + x.2 * y.1 + k * x.2 * y.2)
    map_zero' := by simp
    map_add' y z := by
      rw [← map_add]
      apply congrArg
      simp only [Prod.fst_add, Prod.snd_add]
      ring }
  map_zero' := by ext y; simp
  map_add' x y := by
    ext z
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, Prod.fst_add,
      Prod.snd_add, ← map_add]
    apply congrArg
    ring

theorem form_apply (n : ℕ) (k : ℤ) (x y : ZMod n × ZMod n) :
    form n k x y = zchar n (x.1 * y.2 + x.2 * y.1 + k * x.2 * y.2) := rfl

/-- The marked plane with lift norm `k/n`. -/
def plane (n : ℕ) (hn : 0 < n) (k : ℤ) : Marked (ZMod n × ZMod n) where
  form := form n k
  symm x y := by
    rw [form_apply, form_apply]
    apply congrArg
    ring
  perfect := by
    letI : NeZero n := ⟨hn.ne'⟩
    apply perfect_of_injective
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h (y : ZMod n × ZMod n) : x.1 * y.2 + x.2 * y.1 + k * x.2 * y.2 = 0 := by
      apply zchar_injective hn
      rw [← form_apply, hx, AddMonoidHom.zero_apply, map_zero]
    have hs : x.2 = 0 := by simpa using h (1, 0)
    exact Prod.ext (by simpa [hs] using h (0, 1)) hs
  H := (AddMonoidHom.snd _ _).ker
  self_perp x := by
    change x.2 = 0 ↔ _
    constructor
    · intro hx y
      have hy : y.val.2 = 0 := y.2
      simp [form_apply, hx, hy]
    · intro h
      have hz := h ⟨(1, 0), rfl⟩
      apply zchar_injective hn
      simpa [form_apply] using hz

def planeMark (n : ℕ) (hn : 0 < n) (k : ℤ) : (plane n hn k).H ≃+ ZMod n where
  toFun x := x.val.1
  invFun t := ⟨(t, 0), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Eq.symm x.2))
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem plane_apply (n : ℕ) (hn : 0 < n) (k : ℤ) (x y : ZMod n × ZMod n) :
    (plane n hn k).form x y = zchar n (x.1 * y.2 + x.2 * y.1 + k * x.2 * y.2) := rfl

def hyperbolicIso (n : ℕ) [NeZero n] :
    Isometry (plane n (NeZero.pos n) 0) (hyperbolic (ZMod n)) where
  toAddEquiv := AddEquiv.prodCongr (AddEquiv.refl _)
    (AddEquiv.ofBijective (zform n) (zform_bijective (NeZero.pos n)))
  pairing x y := by
    change zform n x.2 y.1 + zform n y.2 x.1 = _
    simp only [plane_apply, zform_apply, Int.cast_zero, zero_mul, add_zero, ← map_add]
    apply congrArg
    ring
  marked x := by
    change zform n x.2 = 0 ↔ x.2 = 0
    exact map_eq_zero_iff _ (zform_bijective (NeZero.pos n)).1

theorem binary_zero_norm (x : ZMod 2 × ZMod 2) : (plane 2 (by decide) 0).form x x = 0 := by
  rw [plane_apply]
  have h : x.1 * x.2 + x.2 * x.1 + ((0 : ℤ) : ZMod 2) * x.2 * x.2 = 0 :=
    (by decide : ∀ y : ZMod 2 × ZMod 2,
      y.1 * y.2 + y.2 * y.1 + ((0 : ℤ) : ZMod 2) * y.2 * y.2 = 0) x
  rw [h, map_zero]

theorem binary_distinct : ¬Nonempty
    (Isometry (plane 2 (by decide) 1) (plane 2 (by decide) 0)) := by
  rintro ⟨f⟩
  have h := (f.pairing (0, 1) (0, 1)).symm.trans (binary_zero_norm _)
  have he : zchar 2 1 = zchar 2 0 := by simpa [plane_apply] using h
  exact one_ne_zero (zchar_injective (by decide) he)

end RankOne
end
end TorsionRealization
