import TorsionEncoding
import Mathlib.Tactic.Ring

/-!
# Decomposition into the numerator contributions of special points

Over the integers the outer products of unit vectors and sums of two
distinct unit vectors span every symmetric matrix. Modulo a positive square,
arbitrary signed coefficients can be replaced by nonnegative multiplicities
of the two allowed weights, two and any odd number.
-/

namespace TorsionRealization
noncomputable section

/-- Any residue is a nonnegative combination of `2` and `c = 2k+1`. -/
theorem weight_residue (N c : ℕ) (hN : 0 < N) (hc : Odd c) (z : ℤ) :
    ∃ a b : ℕ, (a : ℤ) * 2 + (b : ℤ) * c ≡ z [ZMOD (N : ℤ)^2] := by
  let m := (N : ℤ)^2
  have hm : m ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
  have h (x : ℤ) : ((x % m).toNat : ℤ) ≡ x [ZMOD m] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm)]
    exact Int.emod_emod x m
  obtain ⟨k, rfl⟩ := hc
  refine ⟨(-(z * k) % m).toNat, (z % m).toNat, ?_⟩
  apply Int.ModEq.trans (((h (-(z * k))).mul_right 2).add ((h z).mul_right _))
  have he : -(z * (k : ℤ)) * 2 + z * ((2 * k + 1 : ℕ) : ℤ) = z := by
    push_cast
    ring
  rw [he]

variable {ι : Type} [DecidableEq ι]

/-- The two possible shapes of an integral label used in the decomposition. -/
def SpecialShape (w : ι → ℤ) : Prop :=
  (∃ i, w = Pi.single i 1) ∨
  (∃ i j, i ≠ j ∧ w = Pi.single i 1 + Pi.single j 1)

theorem SpecialShape.nonzero {w : ι → ℤ} (hw : SpecialShape w) (d : ι → ℕ)
    (hd : ∀ i, 1 < d i) : (fun i => (w i : ZMod (d i))) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i = 1 := by
    rcases hw with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact ⟨i, Pi.single_eq_same _ _⟩
    · exact ⟨i, by rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]⟩
  intro h
  letI : Fact (1 < d i) := ⟨hd i⟩
  have h' : (w i : ZMod (d i)) = 0 := congr_fun h i
  rw [hi, Int.cast_one] at h'
  exact one_ne_zero h'

namespace Outer

/-- Matrices generated, modulo `N²`, by the available weighted outer products. -/
def Generated (N c : ℕ) (M : Matrix ι ι ℤ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (w : S → ι → ℤ) (coeff : S → ℕ),
    (∀ s, SpecialShape (w s)) ∧ (∀ s, coeff s = 2 ∨ coeff s = c) ∧
    (∀ i j, (∑ s, (coeff s : ℤ) * w s i * w s j) ≡ M i j [ZMOD (N : ℤ)^2])

variable {N c : ℕ}

theorem zero : Generated N c (0 : Matrix ι ι ℤ) := by
  exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun s => s.elim, fun s => s.elim,
    fun _ _ => by simp⟩

theorem add {M L : Matrix ι ι ℤ} (h : Generated N c M) (h' : Generated N c L) :
    Generated N c (M + L) := by
  obtain ⟨S, _, w, a, hw, ha, hm⟩ := h
  obtain ⟨T, _, v, b, hv, hb, hl⟩ := h'
  refine ⟨S ⊕ T, inferInstance, Sum.elim w v, Sum.elim a b, ?_, ?_, ?_⟩
  · exact Sum.rec hw hv
  · exact Sum.rec ha hb
  · intro i j
    rw [Fintype.sum_sum_type, Matrix.add_apply]
    exact (hm i j).add (hl i j)

theorem sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℤ)
    (h : ∀ i, Generated N c (f i)) : Generated N c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i) ih

def rankOne (z : ℤ) (v : ι → ℤ) : Matrix ι ι ℤ := Matrix.of fun i j => z * v i * v j

theorem rankOne_generated (hN : 0 < N) (hc : Odd c) (z : ℤ) {v : ι → ℤ}
    (hv : SpecialShape v) : Generated N c (rankOne z v) := by
  obtain ⟨a, b, h⟩ := weight_residue N c hN hc z
  let coeff : Fin a ⊕ Fin b → ℕ := Sum.elim (fun _ => 2) (fun _ => c)
  refine ⟨Fin a ⊕ Fin b, inferInstance, fun _ => v, coeff, fun _ => hv, ?_, ?_⟩
  · rintro (_ | _)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro i j
    simp only [Fintype.sum_sum_type, coeff, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    apply Int.ModEq.trans _ ((h.mul_right (v i)).mul_right (v j))
    rw [add_mul, add_mul]
    simp only [mul_assoc]
    exact Int.ModEq.refl _

/-- The off-diagonal entry at both ordered pairs, with zero diagonal. -/
def cross (z : ℤ) (k l : ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j =>
    z * (Pi.single k 1 : ι → ℤ) i * (Pi.single l 1 : ι → ℤ) j +
    z * (Pi.single k 1 : ι → ℤ) j * (Pi.single l 1 : ι → ℤ) i

theorem cross_generated (hN : 0 < N) (hc : Odd c) (z : ℤ) {k l : ι} (hkl : k ≠ l) :
    Generated N c (cross z k l) := by
  let u : ι → ℤ := Pi.single k 1
  let v : ι → ℤ := Pi.single l 1
  have hu : SpecialShape u := Or.inl ⟨k, rfl⟩
  have hv : SpecialShape v := Or.inl ⟨l, rfl⟩
  have huv : SpecialShape (u + v) := Or.inr ⟨k, l, hkl, rfl⟩
  have he : cross z k l = rankOne z (u + v) + rankOne (-z) u + rankOne (-z) v := by
    ext i j
    simp only [u, v, cross, rankOne, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    ring
  rw [he]
  exact add (add (rankOne_generated hN hc z huv) (rankOne_generated hN hc (-z) hu))
    (rankOne_generated hN hc (-z) hv)

variable [Fintype ι]

theorem sum_cross (T : Matrix ι ι ℤ) (i j : ι) :
    (∑ k, ∑ l, cross (T k l) k l) i j = T i j + T j i := by
  simp only [Matrix.sum_apply, cross, Matrix.of_apply, Finset.sum_add_distrib, Pi.single_apply,
    mul_ite, mul_zero, mul_one]
  simp

theorem sum_diagonal (M : Matrix ι ι ℤ) (i j : ι) :
    (∑ k, rankOne (M k k) (Pi.single k 1)) i j = if i = j then M i i else 0 := by
  simp only [Matrix.sum_apply, rankOne, Matrix.of_apply, Pi.single_apply, mul_ite, mul_zero,
    mul_one]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- Decomposition using the diagonal and the strictly upper triangular part. -/
theorem symmetric (M : Matrix ι ι ℤ) (hs : M.IsSymm) (hN : 0 < N) (hc : Odd c) :
    Generated N c M := by
  let r := Fintype.equivFin ι
  let T : Matrix ι ι ℤ := Matrix.of fun k l => if r k < r l then M k l else 0
  have he : (∑ k, rankOne (M k k) (Pi.single k 1)) +
      (∑ k, ∑ l, cross (T k l) k l) = M := by
    ext i j
    rw [Matrix.add_apply, sum_diagonal, sum_cross]
    by_cases hij : i = j
    · subst j
      simp [T]
    · have hn := r.injective.ne hij
      rcases lt_or_gt_of_ne hn with h | h
      · simp [T, h, not_lt_of_ge h.le, hij]
      · simp [T, h, not_lt_of_ge h.le, hij, hs.apply i j]
  rw [← he]
  apply add
  · exact sum _ _ fun k => rankOne_generated hN hc _ (Or.inl ⟨k, rfl⟩)
  · apply sum
    intro k
    apply sum
    intro l
    by_cases h : k = l
    · subst l
      have hz : cross (T k k) k k = 0 := by ext; simp [T, cross]
      rw [hz]
      exact zero
    · exact cross_generated hN hc _ h

end Outer

theorem outer_decomposition_shapes [Fintype ι] (M : Matrix ι ι ℤ) (hs : M.IsSymm)
    (N c : ℕ) (hN : 0 < N) (hc : Odd c) :
    ∃ (S : Type) (_ : Fintype S) (w : S → ι → ℤ) (coeff : S → ℕ),
      (∀ s, SpecialShape (w s)) ∧ (∀ s, coeff s = 2 ∨ coeff s = c) ∧
      (∀ i j, (∑ s, (coeff s : ℤ) * w s i * w s j) ≡ M i j [ZMOD (N : ℤ)^2]) :=
  Outer.symmetric M hs hN hc

omit [DecidableEq ι] in
/-- Selection of special-point contributions. The two types in the paper
have weights `2` and `11`. Each selected vector has nonzero residue. -/
theorem outer_decomposition [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (M : Matrix ι ι ℤ) (hs : M.IsSymm) (N c : ℕ) (hN : 0 < N) (hc : Odd c) :
    ∃ (S : Type) (_ : Fintype S) (w : S → ι → ℤ) (coeff : S → ℕ),
      (∀ s, (fun i => (w s i : ZMod (d i))) ≠ 0) ∧ (∀ s, coeff s = 2 ∨ coeff s = c) ∧
      (∀ i j, (∑ s, (coeff s : ℤ) * w s i * w s j) ≡ M i j [ZMOD (N : ℤ)^2]) := by
  classical
  obtain ⟨S, _, w, a, hw, ha, hm⟩ := outer_decomposition_shapes M hs N c hN hc
  exact ⟨S, inferInstance, w, a, fun s => (hw s).nonzero d hd, ha, hm⟩

end
end TorsionRealization
