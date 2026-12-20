import TorsionEncoding
import TorsionSums
import Mathlib.Data.Matrix.Block

/-!
# A single encoding for a finite family of targets

The cyclic factors of the orthogonal sum are indexed by pairs of a target and
one of its coordinates. The block diagonal numerator serves simultaneously for
the sum and for all individual targets, by projection of the integral labels.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

variable {I : Type*} {A : I → Type*} [∀ i, AddCommGroup (A i)]
  {J : I → Type*} {d : (i : I) → J i → ℕ} {X : ∀ i, Marked (A i)}

/-- Orders indexed by the disjoint union of the coordinate sets. -/
def familyOrder (d : (i : I) → J i → ℕ) (a : Σ i, J i) : ℕ := d a.1 a.2

/-- Collect the individual label coordinates into one integer-modulus product. -/
def familyCoords (e : ∀ i, (X i).H ≃+ CyclicProd (d i)) :
    ((i : I) → (X i).H) ≃+ CyclicProd (familyOrder d) where
  toFun x a := e a.1 (x a.1) a.2
  invFun y i := (e i).symm (fun j => y ⟨i, j⟩)
  left_inv x := funext fun i => (e i).symm_apply_apply (x i)
  right_inv y := by
    funext ⟨i, j⟩
    exact congr_fun ((e i).apply_symm_apply fun k => y ⟨i, k⟩) j
  map_add' x y := by
    funext ⟨i, j⟩
    exact congr_fun (map_add (e i) (x i) (y i)) j

@[simp] theorem familyCoords_apply (e : ∀ i, (X i).H ≃+ CyclicProd (d i))
    (x : (i : I) → (X i).H) (i : I) (j : J i) :
    familyCoords e x ⟨i, j⟩ = e i (x i) j := rfl

/-- Separate choices of cyclic decompositions, including targets with a trivial mark. -/
theorem family_coordinates (X : ∀ i, Marked (A i)) [∀ i, Finite (A i)] :
    ∃ (J : I → Type) (_ : ∀ i, Fintype (J i)) (d : (i : I) → J i → ℕ),
      (∀ i j, 1 < d i j) ∧ Nonempty (∀ i, (X i).H ≃+ CyclicProd (d i)) := by
  choose J hJ d hd e using fun i => cyclic_coordinates (X i).H
  exact ⟨J, hJ, d, hd, ⟨fun i => (e i).some⟩⟩

theorem family_symm [DecidableEq I] {M : (i : I) → Matrix (J i) (J i) ℤ}
    (h : ∀ i, (M i).IsSymm) : (Matrix.blockDiagonal' M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  exact congr_arg Matrix.blockDiagonal' (funext fun i => h i)

namespace Lifts

variable [Fintype I] [DecidableEq I] [∀ i, Finite (A i)]
  (P : ∀ i, Lifts (X i) (d i))

/-- Lifts for the orthogonal sum, by extension by zero away from one summand. -/
def family : Lifts (Marked.pi X) (familyOrder d) where
  coords := (Marked.piMark X).trans (familyCoords fun i => (P i).coords)
  y a := Pi.single a.1 ((P a.1).y a.2)
  test := by
    rintro ⟨i, j⟩ h
    rw [(Marked.pi X).symm]
    change Marked.sumForm X h.val (Pi.single i ((P i).y j)) =
      zchar (d i j) ((P i).coords (Marked.piMark X h i) j)
    rw [Marked.sumForm_single, (X i).symm]
    exact (P i).test j (Marked.piMark X h i)

theorem family_numerator {M : (i : I) → Matrix (J i) (J i) ℤ}
    (hM : ∀ i, (P i).HasNumerator (M i)) :
    (family P).HasNumerator (Matrix.blockDiagonal' M) := by
  rintro ⟨i, j⟩ ⟨k, l⟩
  change Marked.sumForm X (Pi.single i ((P i).y j)) (Pi.single k ((P k).y l)) = _
  rw [Marked.sumForm_single]
  by_cases h : i = k
  · subst k
    rw [Pi.single_eq_same, Matrix.blockDiagonal'_apply_eq]
    exact hM i j l
  · rw [Pi.single_eq_of_ne (Ne.symm h), Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp

end Lifts

variable [∀ i, Fintype (J i)]

/-- One symmetric matrix that suffices for every member of the family.
Its off-diagonal blocks are zero. The construction uses the same integral
columns `w` before projection to the chosen target. -/
theorem encode_family (X : ∀ i, Marked (A i)) (d : (i : I) → J i → ℕ)
    (hd : ∀ i j, 1 < d i j) (e : ∀ i, (X i).H ≃+ CyclicProd (d i)) :
    ∃ M : Matrix (Σ i, J i) (Σ i, J i) ℤ, M.IsSymm ∧
      (∀ a b, a.1 ≠ b.1 → M a b = 0) ∧
      ∀ (k : I) {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] (C : Matrix B V ℤ)
        (hC : Injective C.mulVecLin) (u : Cok Cᵀ ≃+ (X k).H)
        (w : V → (Σ i, J i) → ℤ) (N : ℕ),
        (∀ a, familyOrder d a ∣ N) →
        (∀ v j, (w v ⟨k, j⟩ : ZMod (d k j)) = e k (u (cls C v)) j) →
        (∀ a b, (∑ v, w v a * w v b) ≡ M a b [ZMOD (N : ℤ)^2]) →
        ∃ f : Isometry (gramMarked C hC) (X k), ∀ z, f.toAddEquiv (markMap C hC z) = (u z : A k) := by
  classical
  choose M hs hm using fun i => encode_marked (X i) (d i) (hd i) (e i)
  refine ⟨Matrix.blockDiagonal' M, family_symm hs, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨k, l⟩ h
    exact Matrix.blockDiagonal'_apply_ne M j l h
  · intro k B V _ _ _ C hC u w N hN hw hc
    apply hm k C hC u (fun v i => w v ⟨k, i⟩) N (fun i => hN ⟨k, i⟩) hw
    intro i j
    rw [← Matrix.blockDiagonal'_apply_eq M k i j]
    exact hc _ _

end
end TorsionRealization
