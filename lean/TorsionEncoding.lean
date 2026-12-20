import TorsionPresentation

/-!
# Encoding and reconstruction by the numerator matrix

For an arbitrary block matrix, the integral lifts of the labels give lifts
of the dual generators in `R`. Their pairing is computed by (7). A congruence
of these outer products modulo the square of any common multiple of the
cyclic orders suffices to recover the specified marked isometry.
-/

namespace TorsionRealization
noncomputable section
open Function Matrix

variable {ι B V G : Type*} [AddCommGroup G] {d : ι → ℕ} [Fintype V]

/-- The matrix of outer products (7). -/
def outerSum (w : V → ι → ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ∑ v, w v i * w v j

@[simp] theorem outerSum_apply (w : V → ι → ℤ) (i j : ι) :
    outerSum w i j = ∑ v, w v i * w v j := rfl

theorem outerSum_symm (w : V → ι → ℤ) : (outerSum w).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The rational column associated with the `i`-th cyclic coordinate. -/
def ratColumn (d : ι → ℕ) (w : V → ι → ℤ) (i : ι) : V → ℚ :=
  fun v => (w v i : ℚ) / d i

theorem ratColumn_dot (d : ι → ℕ) (w : V → ι → ℤ) (i j : ι) :
    ratColumn d w i ⬝ᵥ ratColumn d w j =
      (outerSum w i j : ℚ) / ((d i : ℚ) * d j) := by
  simp only [ratColumn, dotProduct, div_mul_div_comm, outerSum_apply, Int.cast_sum, Int.cast_mul]
  simp only [div_eq_mul_inv, Finset.sum_mul]

section MatrixLifts

variable [Fintype B] [DecidableEq V] (C : Matrix B V ℤ)
  (hC : Injective C.mulVecLin) (e : Cok Cᵀ ≃+ CyclicProd d)
  (w : V → ι → ℤ) (hw : ∀ v i, (w v i : ZMod (d i)) = e (cls C v) i)

include hw in
theorem ratColumn_mem (i : ι) : ratColumn d w i ∈ R C := by
  let χ : Cok Cᵀ →+ QZ := (zchar (d i)).comp
    ((Pi.evalAddMonoidHom (fun j => ZMod (d j)) i).comp e.toAddMonoidHom)
  apply lift_mem_R C χ
  intro v
  change qz ((w v i : ℚ) / d i) = zchar (d i) (e (cls C v) i)
  rw [← zchar_int, hw]

/-- Lifts in the torsion cokernel supplied by an integral label assignment. -/
def gramLifts : Lifts (gramMarked C hC) d where
  coords := (markEquiv C hC).symm.trans e
  y i := toG C hC ⟨ratColumn d w i, ratColumn_mem C e w hw i⟩
  test := by
    intro i h
    obtain ⟨z, rfl⟩ := (markEquiv C hC).surjective h
    rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    let x : R C := ⟨ratColumn d w i, ratColumn_mem C e w hw i⟩
    change gramForm C hC (toG C hC x) (markMap C hC z) = zchar (d i) (e z i)
    rw [gramForm_markMap]
    let χ : Cok Cᵀ →+ QZ := (zchar (d i)).comp
      ((Pi.evalAddMonoidHom (fun j => ZMod (d j)) i).comp e.toAddMonoidHom)
    have hχ : latticeChar C x = χ := by
      apply latticeChar_ext C
      intro v
      rw [latticeChar_cls]
      change qz ((w v i : ℚ) / d i) = zchar (d i) (e (cls C v) i)
      rw [← zchar_int, hw]
    exact DFunLike.congr_fun hχ z

theorem gramLifts_E (t : CyclicProd d) :
    (gramLifts C hC e w hw).E t = markMap C hC (e.symm t) := rfl

/-- Formula (7) gives the numerator matrix of the actual Gram torsion. -/
theorem gramLifts_numerator : (gramLifts C hC e w hw).HasNumerator (outerSum w) := by
  intro i j
  let x (k : ι) : R C := ⟨ratColumn d w k, ratColumn_mem C e w hw k⟩
  change gramForm C hC (toG C hC (x i)) (toG C hC (x j)) = _
  rw [gramForm_toG, latticeForm_apply]
  exact congr_arg qz (ratColumn_dot d w i j)

end MatrixLifts

/-- Entrywise congruences modulo the common square imply congruences
modulo every product of coordinate orders. -/
theorem qz_common_square {n m N : ℕ} (hn : n ∣ N) (hm : m ∣ N)
    {a b : ℤ} (h : a ≡ b [ZMOD (N : ℤ)^2]) :
    qz (a / ((n : ℚ) * m)) = qz (b / ((n : ℚ) * m)) := by
  rw [← Nat.cast_mul]
  apply qz_modEq
  apply Int.ModEq.of_dvd _ h
  rw [sq]
  exact_mod_cast mul_dvd_mul hn hm

variable [Fintype ι] {X : Marked G}

theorem isometry_of_numerator (P : Lifts X d) (hd : ∀ i, 1 < d i) {M : Matrix ι ι ℤ}
    (hM : P.HasNumerator M) [Fintype B] [DecidableEq V] (C : Matrix B V ℤ)
    (hC : Injective C.mulVecLin) (u : Cok Cᵀ ≃+ X.H) (w : V → ι → ℤ) (N : ℕ)
    (hN : ∀ i, d i ∣ N) (hw : ∀ v i, (w v i : ZMod (d i)) = P.coords (u (cls C v)) i)
    (hc : ∀ i j, (∑ v, w v i * w v j) ≡ M i j [ZMOD (N : ℤ)^2]) :
    ∃ f : Isometry (gramMarked C hC) X, ∀ z, f.toAddEquiv (markMap C hC z) = (u z : G) := by
  let e := u.trans P.coords
  let Q := gramLifts C hC e w hw
  have hQ : Q.HasNumerator (outerSum w) := gramLifts_numerator C hC e w hw
  have h : ∀ i j, X.form (P.y i) (P.y j) = (gramMarked C hC).form (Q.y i) (Q.y j) := by
    intro i j
    rw [hM, hQ]
    exact (qz_common_square (hN i) (hN j) (hc i j)).symm
  refine ⟨Q.isometry P h hd, fun z => ?_⟩
  have he : Q.E (e z) = markMap C hC z := by
    rw [show Q = gramLifts C hC e w hw from rfl, gramLifts_E, AddEquiv.symm_apply_apply]
  rw [← he, Q.isometry_E]
  exact P.E_coords (u z)

/-- Encoding of an arbitrary target by a symmetric integral matrix.
The isometry is required to agree with the specified label isomorphism on
every element of the transpose cokernel. -/
theorem encode_marked (X : Marked G) (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (e : X.H ≃+ CyclicProd d) :
    ∃ M : Matrix ι ι ℤ, M.IsSymm ∧
      ∀ {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] (C : Matrix B V ℤ)
        (hC : Injective C.mulVecLin) (u : Cok Cᵀ ≃+ X.H) (w : V → ι → ℤ) (N : ℕ),
        (∀ i, d i ∣ N) → (∀ v i, (w v i : ZMod (d i)) = e (u (cls C v)) i) →
        (∀ i j, (∑ v, w v i * w v j) ≡ M i j [ZMOD (N : ℤ)^2]) →
        ∃ f : Isometry (gramMarked C hC) X, ∀ z, f.toAddEquiv (markMap C hC z) = (u z : G) := by
  obtain ⟨P, rfl⟩ := Lifts.exists_coords e
  obtain ⟨M, hs, hm⟩ := P.exists_numerator hd
  exact ⟨M, hs, fun C hC u w N => isometry_of_numerator P hd hm C hC u w N⟩

/-- Criterion for realizing a target, suppressing the pointwise identification. -/
theorem encode (X : Marked G) (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (e : X.H ≃+ CyclicProd d) :
    ∃ M : Matrix ι ι ℤ, M.IsSymm ∧
      ∀ {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] (C : Matrix B V ℤ)
        (hC : Injective C.mulVecLin) (u : Cok Cᵀ ≃+ X.H) (w : V → ι → ℤ) (N : ℕ),
        (∀ i, d i ∣ N) → (∀ v i, (w v i : ZMod (d i)) = e (u (cls C v)) i) →
        (∀ i j, (∑ v, w v i * w v j) ≡ M i j [ZMOD (N : ℤ)^2]) →
        Nonempty (Isometry (gramMarked C hC) X) := by
  obtain ⟨M, hs, h⟩ := encode_marked X d hd e
  refine ⟨M, hs, ?_⟩
  intro B V _ _ _ C hC u w N hN hw hc
  obtain ⟨f, _⟩ := h C hC u w N hN hw hc
  exact ⟨f⟩

end
end TorsionRealization
