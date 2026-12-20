import TorsionSums

/-!
# The local marked groups for square-order sufficiency

A cyclic group of order `a²` has its order-`a` isotropic subgroup. Two groups
of orders `a²p` and `b²p` are paired with opposite signs. In this second
case the mark consists of `(as,bt)` with `s = t mod p`. Orthogonality to the
three displayed generators in the paper recovers precisely this condition.
-/

namespace TorsionRealization
noncomputable section
open Function

theorem zform_zero_iff {m : ℕ} (hm : 0 < m) (x y : ZMod m) :
    zform m x y = 0 ↔ x * y = 0 := by
  rw [zform_apply, ← (zchar_injective hm).eq_iff (a := x * y) (b := 0), map_zero]

/-- In the cyclic group of order `ab`, the annihilator of `b` is the subgroup
of multiples of `a`. -/
theorem zmod_annihilator {m a b : ℕ} (he : m = a * b) (hb : 0 < b) (x : ZMod m) :
    x * b = 0 ↔ ∃ s : ℤ, x = ((a * s : ℤ) : ZMod m) := by
  constructor
  · obtain ⟨r, rfl⟩ := ZMod.intCast_surjective x
    intro h
    have h' : ((r * b : ℤ) : ZMod m) = 0 := by rwa [Int.cast_mul, Int.cast_natCast]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, he, Nat.cast_mul,
      mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr hb.ne')] at h'
    obtain ⟨s, hs⟩ := h'
    exact ⟨s, by rw [hs]⟩
  · rintro ⟨s, rfl⟩
    have hm : (a : ZMod m) * b = 0 := by rw [← Nat.cast_mul, ← he, ZMod.natCast_self]
    rw [Int.cast_mul, Int.cast_natCast, mul_right_comm, hm, zero_mul]

/-- Multiplication by `a`, from the cyclic group of order `a` to the one of
order `a²`. -/
def squareScale (a : ℕ) : ZMod a →+ ZMod (a ^ 2) :=
  ZMod.lift a ⟨zmultiplesHom _ (a : ZMod (a ^ 2)), by
    rw [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast, ← sq, ← Nat.cast_pow,
      ZMod.natCast_self]⟩

@[simp] theorem squareScale_int (a : ℕ) (s : ℤ) :
    squareScale a s = ((a * s : ℤ) : ZMod (a ^ 2)) := by
  rw [squareScale, ZMod.lift_coe, zmultiplesHom_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    mul_comm]

@[simp] theorem squareScale_one (a : ℕ) : squareScale a 1 = a := by
  simpa using squareScale_int a 1

theorem squareScale_injective {a : ℕ} (ha : 0 < a) : Injective (squareScale a) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨s, rfl⟩ := ZMod.intCast_surjective x
  rw [squareScale_int, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, sq,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr ha.ne'), ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact id

theorem squareScale_mem {a : ℕ} (ha : 0 < a) (x : ZMod (a ^ 2)) :
    x ∈ (squareScale a).range ↔ x * a = 0 := by
  rw [zmod_annihilator (sq a) ha]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨s, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨s, squareScale_int _ _⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, squareScale_int _ _⟩

/-- The cyclic target with unit generator norm `1/a²`. -/
def squareCyclic (a : ℕ) (ha : 0 < a) : Marked (ZMod (a ^ 2)) where
  form := zform (a ^ 2)
  symm x y := by rw [zform_apply, zform_apply, mul_comm]
  perfect := zform_bijective (pow_pos ha _)
  H := (squareScale a).range
  self_perp x := by
    rw [squareScale_mem ha]
    constructor
    · rintro hx ⟨_, y, rfl⟩
      obtain ⟨s, rfl⟩ := ZMod.intCast_surjective y
      change zform (a ^ 2) x (squareScale a s) = 0
      rw [zform_zero_iff (pow_pos ha _), squareScale_int, Int.cast_mul, Int.cast_natCast,
        ← mul_assoc, hx, zero_mul]
    · intro h
      have h' := h ⟨a, 1, squareScale_one a⟩
      exact (zform_zero_iff (pow_pos ha 2) x _).1 h'

/-- The distinguished subgroup of the cyclic target has the prescribed order and type. -/
def squareCyclicMark (a : ℕ) (ha : 0 < a) : (squareCyclic a ha).H ≃+ ZMod a :=
  (AddEquiv.ofBijective (squareScale a).rangeRestrict
    ⟨fun _ _ h => squareScale_injective ha (congr_arg Subtype.val h),
      (squareScale a).rangeRestrict_surjective⟩).symm

namespace Opposite

/-- The form with orthogonal generators of opposite unit norms. -/
def form (n m : ℕ) : ZMod n × ZMod m →+ ZMod n × ZMod m →+ QZ :=
  pullForm (zform n) (AddMonoidHom.fst _ _) - pullForm (zform m) (AddMonoidHom.snd _ _)

@[simp] theorem form_apply {n m : ℕ} (x y : ZMod n × ZMod m) :
    form n m x y = zform n x.1 y.1 - zform m x.2 y.2 := rfl

theorem perfect {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : Bijective (form n m) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  apply perfect_of_injective
  rw [injective_iff_map_eq_zero]
  intro x h
  have h' (y : ZMod n × ZMod m) : zform n x.1 y.1 - zform m x.2 y.2 = 0 :=
    DFunLike.congr_fun h y
  apply Prod.ext
  · apply (zform_bijective hn).1
    ext t
    simpa using h' (t, 0)
  · apply (zform_bijective hm).1
    ext t
    simpa using h' (0, t)

/-- The simultaneous residue condition describing the three-generator subgroup. -/
def mark (a b p : ℕ) : AddSubgroup (ZMod (a ^ 2 * p) × ZMod (b ^ 2 * p)) where
  carrier := {x | ∃ s t : ℤ, x.1 = ((a * s : ℤ) : ZMod (a ^ 2 * p)) ∧
    x.2 = ((b * t : ℤ) : ZMod (b ^ 2 * p)) ∧ (s : ZMod p) = (t : ZMod p)}
  zero_mem' := ⟨0, 0, by simp, by simp, rfl⟩
  add_mem' := by
    rintro x y ⟨s, t, hx, hx', hst⟩ ⟨u, v, hy, hy', huv⟩
    exact ⟨s + u, t + v, by rw [Prod.fst_add, hx, hy, mul_add, Int.cast_add],
      by rw [Prod.snd_add, hx', hy', mul_add, Int.cast_add],
      by rw [Int.cast_add, Int.cast_add, hst, huv]⟩
  neg_mem' := by
    rintro x ⟨s, t, hx, hx', hst⟩
    exact ⟨-s, -t, by rw [Prod.fst_neg, hx, mul_neg, Int.cast_neg],
      by rw [Prod.snd_neg, hx', mul_neg, Int.cast_neg],
      by rw [Int.cast_neg, Int.cast_neg, hst]⟩

theorem scaled {a : ℕ} (ha : 0 < a) (p : ℕ) (s t : ℤ) :
    zform (a ^ 2 * p) ((a * s : ℤ) : ZMod (a ^ 2 * p)) ((a * t : ℤ) : ZMod (a ^ 2 * p)) =
      zchar p ((s : ZMod p) * t) := by
  rw [zform_apply, ← Int.cast_mul, ← Int.cast_mul, zchar_int, zchar_int]
  push_cast
  rw [mul_mul_mul_comm, ← sq,
    mul_div_mul_left _ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr ha.ne'))]

theorem self_perp {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (x : ZMod (a ^ 2 * p) × ZMod (b ^ 2 * p)) :
    x ∈ mark a b p ↔ ∀ y : mark a b p, form _ _ x y = 0 := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩ ⟨y, u, v, hu, hv, h'⟩
    change form _ _ x y = 0
    rw [form_apply, hs, ht, hu, hv, scaled ha, scaled hb, h, h', sub_self]
  · intro h
    have h1 : (((a * p : ℕ) : ZMod (a ^ 2 * p)), (0 : ZMod (b ^ 2 * p))) ∈ mark a b p := by
      exact ⟨p, 0, by simp, by simp, by simp⟩
    have h2 : ((0 : ZMod (a ^ 2 * p)), ((b * p : ℕ) : ZMod (b ^ 2 * p))) ∈ mark a b p := by
      exact ⟨0, p, by simp, by simp, by simp⟩
    have h3 : ((a : ZMod (a ^ 2 * p)), (b : ZMod (b ^ 2 * p))) ∈ mark a b p :=
      ⟨1, 1, by simp, by simp, rfl⟩
    have h1' : x.1 * (a * p : ℕ) = 0 := by
      have h' : zform _ x.1 (a * p : ℕ) - zform _ x.2 0 = 0 := h ⟨_, h1⟩
      rwa [map_zero, sub_zero, zform_zero_iff (Nat.mul_pos (pow_pos ha _) hp)] at h'
    have h2' : x.2 * (b * p : ℕ) = 0 := by
      have h' : zform _ x.1 0 - zform _ x.2 (b * p : ℕ) = 0 := h ⟨_, h2⟩
      rwa [map_zero, zero_sub, neg_eq_zero,
        zform_zero_iff (Nat.mul_pos (pow_pos hb _) hp)] at h'
    obtain ⟨s, hs⟩ := (zmod_annihilator (by rw [sq, mul_assoc]) (Nat.mul_pos ha hp) x.1).1 h1'
    obtain ⟨t, ht⟩ := (zmod_annihilator (by rw [sq, mul_assoc]) (Nat.mul_pos hb hp) x.2).1 h2'
    refine ⟨s, t, hs, ht, ?_⟩
    have h' : zform _ x.1 a - zform _ x.2 b = 0 := h ⟨_, h3⟩
    rw [sub_eq_zero, hs, ht] at h'
    apply zchar_injective hp
    simpa using (show zchar p ((s : ZMod p) * ((1 : ℤ) : ZMod p)) =
        zchar p ((t : ZMod p) * ((1 : ℤ) : ZMod p)) from by
      rw [← scaled ha, ← scaled hb]
      simpa using h')

end Opposite

/-- Pairing two cyclic factors with a common residual factor `p`.
The application takes `a` and `b` to be powers of the same prime `p`. -/
def oppositePair (a b p : ℕ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    Marked (ZMod (a ^ 2 * p) × ZMod (b ^ 2 * p)) where
  form := Opposite.form _ _
  symm x y := by simp only [Opposite.form_apply, zform_apply, mul_comm x.1, mul_comm x.2]
  perfect := Opposite.perfect (Nat.mul_pos (pow_pos ha _) hp) (Nat.mul_pos (pow_pos hb _) hp)
  H := Opposite.mark _ _ _
  self_perp := Opposite.self_perp ha hb hp

end
end TorsionRealization
