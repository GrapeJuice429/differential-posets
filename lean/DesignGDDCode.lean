import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Interpolation on product alphabets

For every number of columns, a fixed divisibility condition on the
alphabet size suffices for interpolation on any prescribed set of
columns. Each prime-power factor is large enough to supply a field of
evaluation points. We use independent Vandermonde systems in the factors.
-/

noncomputable section
namespace TorsionRealization.Design.GDD
open Finset
open scoped Classical

variable {I A : Type} {k s l : ℕ}

/-- Any `k` entries determine a word. The number of inputs is exactly
the number of assignments to `k` entries. -/
structure Code (I : Type) (k : ℕ) (A : Type) where
  run : (Fin k → A) → I → A
  separate : ∀ S : Finset I, S.card = k → ∀ x y,
    (∀ i ∈ S, run x i = run y i) → x = y

theorem Code.interpolate [Fintype A] (C : Code I k A) (S : Finset I) (h : S.card = k)
    (f : I → A) : ∃! x, ∀ i ∈ S, C.run x i = f i := by
  let g : (Fin k → A) → (S → A) := fun x i => C.run x i
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun x y he => C.separate S h x y (fun i hi => congrFun he ⟨i,hi⟩),
      by simp [h]⟩
  obtain ⟨x,hx⟩ := hg.surjective (fun i => f i.val)
  refine ⟨x,fun i hi => congrFun hx ⟨i,hi⟩,fun y hy => hg.injective ?_⟩
  rw [hx]
  exact funext fun i => hy i i.property

theorem Code.pair [Fintype A] (C : Code I 2 A) {i j : I} (h : i ≠ j) (a b : A) :
    ∃! x, C.run x i = a ∧ C.run x j = b := by
  obtain ⟨x,hx,hu⟩ := C.interpolate {i,j} (by simp [h]) (fun u => if u = i then a else b)
  refine ⟨x,⟨by simpa using hx i (by simp),by simpa [h.symm] using hx j (by simp)⟩,?_⟩
  rintro y ⟨hi,hj⟩
  apply hu
  simp [hi,hj,h.symm]

/-- Polynomial evaluation at distinct field elements. -/
def fieldCode (k : ℕ) {K : Type} [Field K] (e : I ↪ K) : Code I k K where
  run x i := ∑ j : Fin k, x j * e i ^ j.val
  separate S h x y he := by
    let t := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans h)).symm
    let u := fun i : Fin k => e (t i)
    have hu : Function.Injective u :=
      e.injective.comp (Subtype.val_injective.comp t.injective)
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hu
    intro j
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (he (t j) (t j).property)

/-- Coordinatewise interpolation on a Cartesian product. -/
def productCode {J : Type} {K : J → Type} (C : ∀ j, Code I k (K j)) :
    Code I k (∀ j, K j) where
  run x i j := (C j).run (fun a => x a j) i
  separate S h x y he := by
    funext a j
    exact congrFun ((C j).separate S h (fun t => x t j) (fun t => y t j)
      (fun i hi => congrFun (he i hi) j)) a

/-- Ensure every prime-power component has at least `l` elements. -/
def factor (l : ℕ) := l.factorial ^ l

theorem factor_pos (l : ℕ) : 0 < factor l := Nat.pow_pos (Nat.factorial_pos _)

theorem factor_bound {p : ℕ} (hs : 0 < s) (hl : factor l ∣ s) (hp : p ∈ s.primeFactors) :
    l ≤ p ^ s.factorization p := by
  obtain ⟨hp,hps,_⟩ := Nat.mem_primeFactors.mp hp
  have h : 1 ≤ s.factorization p := (hp.dvd_iff_one_le_factorization hs.ne').mp hps
  rcases le_total l p with hle|hle
  · exact hle.trans (le_self_pow₀ hp.one_lt.le (Nat.ne_of_gt h))
  · have hd : p^l ∣ s := dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hle) l) hl
    exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp.two_le l).trans
      (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hs.ne').mp hd)))

/-- A field of the indicated size for each prime-power factor. -/
theorem field_factor [Fintype I] (k : ℕ) (hs : 0 < s) (hl : factor (Fintype.card I) ∣ s)
    (p : s.primeFactors) :
    ∃ (K : Type) (_ : Fintype K) (_ : AddCommGroup K),
      Fintype.card K = p.val ^ s.factorization p ∧ Nonempty (Code I k K) := by
  obtain ⟨hp,hps,_⟩ := Nat.mem_primeFactors.mp p.property
  letI : Fact p.val.Prime := ⟨hp⟩
  let K := GaloisField p.val (s.factorization p)
  letI : Fintype K := Fintype.ofFinite K
  have hh : Fintype.card K = p.val ^ s.factorization p := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ (Nat.ne_of_gt ((hp.dvd_iff_one_le_factorization hs.ne').mp hps))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card K from (factor_bound hs hl p.property).trans hh.ge)
  exact ⟨K,inferInstance,inferInstance,hh,⟨fieldCode k e⟩⟩

theorem alphabet (I : Type) [Fintype I] (k : ℕ) (hs : 0 < s)
    (hl : factor (Fintype.card I) ∣ s) :
    ∃ (A : Type) (_ : Fintype A) (_ : AddCommGroup A), Fintype.card A = s ∧
      Nonempty (Code I k A) := by
  choose K f a h C using field_factor k hs hl
  letI : ∀ p, Fintype (K p) := f
  letI : ∀ p, AddCommGroup (K p) := a
  refine ⟨(∀ p, K p),inferInstance,inferInstance,?_,⟨productCode fun p => (C p).some⟩⟩
  rw [Fintype.card_pi]
  simp_rw [h]
  exact (prod_attach s.primeFactors (fun p => p ^ s.factorization p)).trans
    (Nat.factorization_prod_pow_eq_self hs.ne')

end TorsionRealization.Design.GDD
