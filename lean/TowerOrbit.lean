import TowerUyarCharacters
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Explicit irreducibles of cyclic semidirect products

For a finite group acting on a cyclic group through units, represent a
stable set of characters by monomial matrices. A Fourier coefficient of
the character recovers the twist on each stabilizer. Summing its squared
norm over the cyclic subgroup counts fixed points, so one orbit gives an
irreducible representation.
-/
namespace Critical.Orbit
open Gaetz Finset Multiplicative
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n] {A : Type} [Group A]

/-- The specified unit acts by multiplication on the cyclic group. -/
def action (v : A →* (ZMod n)ˣ) : A →* MulAut (Multiplicative (ZMod n)) where
  toFun a := {
    toFun := fun z => ofAdd ((v a : ZMod n) * z.toAdd)
    invFun := fun z => ofAdd (((v a)⁻¹ : (ZMod n)ˣ) * z.toAdd)
    left_inv := fun z => by simp [← mul_assoc]
    right_inv := fun z => by simp [← mul_assoc]
    map_mul' := fun z w => congrArg ofAdd (mul_add _ z.toAdd w.toAdd)
  }
  map_one' := by ext z; simp
  map_mul' a b := by ext z; simp [mul_assoc]

abbrev Affine (v : A →* (ZMod n)ˣ) := Multiplicative (ZMod n) ⋊[action v] A

instance affineFinite [Fintype A] (v : A →* (ZMod n)ˣ) : Fintype (Affine v) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def coords (v : A →* (ZMod n)ˣ) : ZMod n × A ≃ Affine v where
  toFun z := ⟨ofAdd z.1,z.2⟩
  invFun z := (z.left.toAdd,z.right)
  left_inv _ := rfl
  right_inv _ := rfl

lemma order [Fintype A] (v : A →* (ZMod n)ˣ) :
    Fintype.card (Affine v) = n * Fintype.card A := by
  rw [← Fintype.card_congr (coords v),Fintype.card_prod,ZMod.card]

noncomputable section

private lemma fourier (x y : ZMod n) :
    ∑ k : ZMod n, ZMod.stdAddChar (x*k) * conj (ZMod.stdAddChar (y*k)) =
      if x = y then (n:ℂ) else 0 := by
  have inv (a : ZMod n) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  simp only [inv,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← sub_mul]
  split
  · next h => simp [h,AddChar.map_zero_eq_one,ZMod.card]
  · next h =>
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (sub_ne_zero.mpr h))

private lemma extract (S : Finset (ZMod n)) (y : ZMod n) :
    ∑ k : ZMod n, (∑ x ∈ S, ZMod.stdAddChar (x*k)) * conj (ZMod.stdAddChar (y*k)) =
      if y ∈ S then (n:ℂ) else 0 := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [fourier]

private lemma square (S : Finset (ZMod n)) :
    ∑ k : ZMod n, Complex.normSq (∑ x ∈ S, ZMod.stdAddChar (x*k)) =
      (S.card : ℝ) * n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← Complex.mul_conj, map_sum, mul_sum]
  rw [sum_comm]
  simp [extract]

end

/-- A weight orbit and a twist. The sign lives in the additive group of
order two, and will be evaluated by its standard additive character. -/
structure Label (n : ℕ) (A : Type) where
  weights : Finset (ZMod n)
  sign : A → ZMod 2

variable {v : A →* (ZMod n)ˣ} [Fintype A]

def fixed (v : A →* (ZMod n)ˣ) (s : Label n A) (a : A) :=
  s.weights.filter fun x => x * (v a : ZMod n) = x

def Good (v : A →* (ZMod n)ˣ) (s : Label n A) : Prop :=
  (∀ x ∈ s.weights, ∀ a, x * (v a : ZMod n) ∈ s.weights) ∧
  s.sign 1 = 0 ∧ (∀ a b, s.sign (a*b) = s.sign a + s.sign b) ∧
  (∑ a, (fixed v s a).card) = Fintype.card A

def Apart (v : A →* (ZMod n)ˣ) (s t : Label n A) : Prop :=
  ∃ a, ∃ x ∈ fixed v s a, x ∉ fixed v t a ∨ s.sign a ≠ t.sign a


instance (s : Label n A) : Decidable (Good v s) := by unfold Good; infer_instance
instance (s t : Label n A) : Decidable (Apart v s t) := by unfold Apart; infer_instance

namespace Good
variable {s t : Label n A} (h : Good v s)

def shift (a : A) (x : s.weights) : s.weights :=
  ⟨x.val * (v a : ZMod n), h.1 x x.2 a⟩

omit [NeZero n] in
lemma shift_one (x : s.weights) : h.shift 1 x = x := by
  apply Subtype.ext
  simp [shift]

omit [NeZero n] in
lemma shift_mul (a b : A) (x : s.weights) : h.shift (a*b) x = h.shift b (h.shift a x) := by
  apply Subtype.ext
  simp [shift,mul_assoc]

noncomputable section

def op (g : Affine v) : Module.End ℂ (s.weights → ℂ) where
  toFun f x := ZMod.stdAddChar (s.sign g.right) * ZMod.stdAddChar (x.val*g.left.toAdd) *
    f (h.shift g.right x)
  map_add' f l := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring

def rep : ComplexRep (Affine v) (s.weights → ℂ) where
  toFun := h.op
  map_one' := by
    ext f x
    simp [op,shift_one,h.2.1,AddChar.map_zero_eq_one]
  map_mul' g k := by
    apply LinearMap.ext
    intro f
    funext x
    change ZMod.stdAddChar (s.sign (g.right*k.right)) *
        ZMod.stdAddChar (x.val*(g.left.toAdd+(v g.right : ZMod n)*k.left.toAdd)) *
        f (h.shift (g.right*k.right) x) =
      ZMod.stdAddChar (s.sign g.right) * ZMod.stdAddChar (x.val * g.left.toAdd) *
        (ZMod.stdAddChar (s.sign k.right) *
          ZMod.stdAddChar ((x.val*(v g.right : ZMod n))*k.left.toAdd) *
          f (h.shift k.right (h.shift g.right x)))
    rw [shift_mul,h.2.2.1,mul_add,← mul_assoc,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    ring

theorem trace (k : ZMod n) (a : A) :
    h.rep.character (coords v (k,a)) =
      ZMod.stdAddChar (s.sign a) * ∑ x ∈ fixed v s a, ZMod.stdAddChar (x*k) := by
  rw [ComplexRep.character,LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _),
    Matrix.trace, fixed, sum_filter, mul_sum, ← sum_coe_sort s.weights]
  apply sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change ZMod.stdAddChar (s.sign a) * ZMod.stdAddChar (x.val*k) *
    (Pi.single x 1 : ↥s.weights → ℂ) (h.shift a x) = _
  have eq : h.shift a x = x ↔ x.val * (v a : ZMod n) = x.val :=
    ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  simp [Pi.single_apply,eq,mul_ite]

theorem norm :
    (∑ g : Affine v, Complex.normSq (h.rep.character g)) = (Fintype.card (Affine v) : ℝ) := by
  rw [← (coords v).sum_comp (fun g => Complex.normSq (h.rep.character g)),
    Fintype.sum_prod_type_right,order]
  have one (a : A) : Complex.normSq (ZMod.stdAddChar (s.sign a)) = 1 := by
    simp [ZMod.stdAddChar_apply,Complex.normSq_eq_norm_sq]
  simp only [h.trace,map_mul,one,one_mul,square]
  rw [← sum_mul, ← Nat.cast_sum,h.2.2.2,Nat.cast_mul,mul_comm]

def irrep : IrreducibleCharacter (Affine v) :=
  ⟨h.rep.character,⟨⟨_,basedMatrix h.rep,fun g => (based_trace h.rep g).symm⟩,h.norm⟩⟩

theorem degree : charDegree h.irrep = s.weights.card := by
  have e : (charDegree h.irrep : ℂ) = s.weights.card := by
    rw [← charDegree_one]
    change h.rep.character 1 = _
    simp [ComplexRep.character,Module.finrank_fintype_fun_eq_card]
  exact_mod_cast e

end
end Good


/-- Extracting a single Fourier coefficient detects different supports
and different stabilizer twists alike. -/
theorem distinct {s t : Label n A} (h : Good v s) (k : Good v t)
    (apart : Apart v s t) : h.irrep ≠ k.irrep := by
  intro same
  obtain ⟨a,x,hx,hsep⟩ := apart
  have eq (z : ZMod n) :
      h.rep.character (coords v (z,a)) * conj (ZMod.stdAddChar (x*z)) =
      k.rep.character (coords v (z,a)) * conj (ZMod.stdAddChar (x*z)) :=
    congrArg (· * conj (ZMod.stdAddChar (x*z)))
      (congrFun (congrArg Subtype.val same) (coords v (z,a)))
  have e := sum_congr (s₁ := univ) rfl fun z _ => eq z
  simp only [h.trace,k.trace,mul_assoc,← mul_sum,extract,if_pos hx] at e
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases ht : x ∈ fixed v t a
  · rw [if_pos ht] at e
    exact hsep.elim (fun h => h ht) fun h => h (ZMod.injective_stdAddChar
      (mul_right_cancel₀ hn e))
  · rw [if_neg ht,mul_zero] at e
    have hz : ZMod.stdAddChar (s.sign a) ≠ 0 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _
    exact (mul_ne_zero hz hn) e

theorem complete {I : Type} [Fintype I] (f : I → Label n A)
    (ok : ∀ i, Good v (f i)) (sep : ∀ i j, i ≠ j → Apart v (f i) (f j))
    (size : ∑ i, (f i).weights.card ^ 2 = n * Fintype.card A) :
    ∃ e : I ≃ IrreducibleCharacter (Affine v), ∀ i, charDegree (e i) = (f i).weights.card := by
  let χ i := (ok i).irrep
  have inj : Function.Injective χ := fun i j h =>
    by_contra fun hij => distinct (ok i) (ok j) (sep i j hij) h
  have total : ∑ i, charDegree (χ i)^2 = Fintype.card (Affine v) := by
    simp only [χ,Good.degree,order,size]
  exact ⟨Equiv.ofBijective χ ⟨inj,irreducibles_complete_of_degree_squares χ inj total⟩,
    fun i => (ok i).degree⟩

end Critical.Orbit
