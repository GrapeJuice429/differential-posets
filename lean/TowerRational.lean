import TowerRationalIntegral
import TowerLowRanks

/-!
# The rank-one Smith factors in §8 of the critical-groups paper

The rational calculation applies to the actual integer pencil after
coefficient extension. The integral result classifies any Smith diagonal
in the sense of `PolynomialSmith`. The two applications are rank one
in at least two colors and rank two in one color.
-/

noncomputable section
namespace Critical
open Module Polynomial
open scoped Classical Matrix

namespace Pencil

variable {c : ℕ} {M : Type} [AddCommGroup M] {I : Type} [Fintype I]

/-- Extend coefficients of the integer pencil along `ℤ[X] → ℚ[X]`. -/
def rationalMatrix (B : Basis I ℤ M) (T : Module.End ℤ M) : Matrix I I ℚ[X] :=
  (pencilMatrix B T).map (Polynomial.map (Int.castRingHom ℚ))

private theorem weight_square (d : Fin c → ℕ) (R : Type) [CommRing R] :
    (fun i => C (d i : R)) ⬝ᵥ (fun i => C (d i : R)) = C (Young.parameter d : R) := by
  simp [dotProduct,Young.parameter,pow_two]

private theorem weight_pos (d : Fin c → ℕ) (a : Fin c) (hd : ∀ i, 0 < d i) :
    0 < Young.parameter d :=
  Finset.sum_pos (fun i _ => pow_pos (hd i) _) ⟨a,Finset.mem_univ _⟩

variable {B : Basis (Fin c) ℤ M} {T : Module.End ℤ M} (d : Fin c → ℕ)
  (hT : ∀ i j, B.repr (T (B j)) i = (d i : ℤ) * d j)
include hT

theorem rankOne_pencil :
    pencilMatrix B T = (X : ℤ[X]) • (1 : Matrix (Fin c) (Fin c) ℤ[X]) -
      Matrix.vecMulVec (fun i => C (d i : ℤ)) (fun i => C (d i : ℤ)) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;>
    simp [pencilMatrix,Matrix.vecMulVec_apply,hT,hij,LinearMap.toMatrix_apply]

/-- The original determinant is monic with the two predicted root multiplicities. -/
theorem rankOne_det (hc : 0 < c) :
    (pencilMatrix B T).det = X ^ (c - 1) * (X - C (Young.parameter d : ℤ)) ∧
      (pencilMatrix B T).det.Monic := by
  let v := fun i => (d i : ℤ)
  have he : (pencilMatrix B T).det = (Matrix.vecMulVec v v).charpoly := by
    rw [rankOne_pencil d hT,Matrix.charpoly]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    rw [Matrix.sub_apply,Matrix.smul_one_eq_diagonal,Matrix.charmatrix_apply,
      Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,C_mul]
  have hs : v ⬝ᵥ v = Young.parameter d := by simp [v,dotProduct,Young.parameter,pow_two]
  rw [he]
  refine ⟨?_,Matrix.charpoly_monic _⟩
  rw [Matrix.charpoly_vecMulVec,Fintype.card_fin,hs,smul_eq_C_mul,
    mul_sub,← pow_succ,Nat.sub_add_cancel hc,mul_comm (C _)]

theorem rankOne_rationalMatrix :
    rationalMatrix B T = (X : ℚ[X]) • (1 : Matrix (Fin c) (Fin c) ℚ[X]) -
      Matrix.vecMulVec (fun i => C (d i : ℚ)) (fun i => C (d i : ℚ)) := by
  rw [rationalMatrix,rankOne_pencil d hT]
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [hij,Matrix.vecMulVec_apply,
    Polynomial.map_sub,Polynomial.map_mul]

/-- Over `ℚ[X]` the two exceptional positions can be prescribed. -/
theorem rankOne_rational_smith (hd : ∀ i, 0 < d i) {a b : Fin c} (hab : a ≠ b) :
    ∃ U V : (Fin c → ℚ[X]) ≃ₗ[ℚ[X]] (Fin c → ℚ[X]), ∀ y i,
      U (rationalMatrix B T *ᵥ y) i =
        rankOneFactor a b X (C (Young.parameter d : ℚ)) i * V y i := by
  rw [rankOne_rationalMatrix d hT]
  exact rankOne_smith hab X (C (Young.parameter d : ℚ)) (fun i => C (d i : ℚ))
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hd _).ne')))
    (weight_square d ℚ)
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (weight_pos d a hd).ne')))

/-- Apply the one-unit obstruction argument and identify every other factor. -/
theorem rankOne_basis_unique (hc : 2 ≤ c) (hd : ∀ i, 0 < d i)
    {J : Type} [Fintype J] {P : J → ℤ[X]} (hP : ∀ i j, P i ∣ P j ∨ P j ∣ P i)
    (U V : (Fin c → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X]))
    (hUV : ∀ y j, U (pencil B T y) j = P j * V y j) :
    Fintype.card J = c ∧ ∃ a b : J, a ≠ b ∧ ∀ j,
      P j = rankOneFactor a b X (C (Young.parameter d : ℤ)) j ∨
      P j = -rankOneFactor a b X (C (Young.parameter d : ℤ)) j := by
  obtain ⟨s,t,hst⟩ := Fintype.one_lt_card_iff.mp
    (show 1 < Fintype.card (Fin c) by rwa [Fintype.card_fin])
  have hu := unit_entry U V hUV hP hst (by
    rw [hT]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (hd _).ne') (Nat.cast_ne_zero.mpr (hd _).ne'))
  refine ⟨(card_eq U).symm.trans (Fintype.card_fin _),?_⟩
  refine rankOne_integral_unique U V ?_ (weight_square d ℤ)
    (Nat.cast_ne_zero.mpr (weight_pos d s hd).ne') hu
  intro y j
  rw [← hUV,pencil,Matrix.mulVecLin_apply,rankOne_pencil d hT,rankOne_apply]

end Pencil

namespace Young
open Gaetz Pencil

variable {c : ℕ} (d : Fin c → ℕ) {J : Type} [Fintype J] {P : J → ℤ[X]}

/-- Rank-one diagrams indexed by the color of the unique box. -/
def rankOneBasis (c : ℕ) : Basis (Fin c) ℤ (Level c 1) :=
  (Pi.basisFun ℤ (DiagramsAt c 1)).reindex
    (Equiv.ofBijective coloredBox (coloredBox_bijective c)).symm

theorem rankOneBasis_entry (i j : Fin c) :
    (rankOneBasis c).repr (W d 1 (rankOneBasis c j)) i = (d i : ℤ) * d j := by
  rw [rankOneBasis,Basis.repr_reindex_apply,Basis.reindex_apply,Pi.basisFun_repr,
    Pi.basisFun_apply]
  exact rank_one_basis d j i

/-- The monic determinant of the weighted rank-one pencil. -/
theorem rank_one_pencil_det (hc : 0 < c) :
    (pencilMatrix (rankOneBasis c) (W d 1)).det =
      X ^ (c - 1) * (X - C (parameter d : ℤ)) ∧
    (pencilMatrix (rankOneBasis c) (W d 1)).det.Monic :=
  rankOne_det d (rankOneBasis_entry d) hc

/-- The rational Smith form in rank one, including the multiplicity `c - 2`. -/
theorem rank_one_rational_smith (hc : 2 ≤ c) (hd : ∀ i, 0 < d i) :
    ∃ (Q : Fin c → ℚ[X]) (a b : Fin c), a ≠ b ∧ Q a = 1 ∧
      Q b = X * (X - C (parameter d : ℚ)) ∧ (∀ i, i ≠ a → i ≠ b → Q i = X) ∧
      Nat.card {i // Q i = X} = c - 2 ∧ (∀ i, (Q i).Monic) ∧
      (∀ i j, Q i ∣ Q j ∨ Q j ∣ Q i) ∧
      ∃ U V : (Fin c → ℚ[X]) ≃ₗ[ℚ[X]] (Fin c → ℚ[X]), ∀ y i,
        U (rationalMatrix (rankOneBasis c) (W d 1) *ᵥ y) i = Q i * V y i := by
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp
    (show 1 < Fintype.card (Fin c) by rwa [Fintype.card_fin])
  refine ⟨rankOneFactor a b X (C (parameter d : ℚ)),a,b,hab,?_,?_,?_,?_,
    rankOneFactor_monic _ _ _,rankOneFactor_chain _ _ _ _,
    rankOne_rational_smith d (rankOneBasis_entry d) hd hab⟩
  · simp [rankOneFactor]
  · simp [rankOneFactor,hab.symm]
  · intro i ha hb
    simp [rankOneFactor,ha,hb]
  rw [rankOneFactor_middle hab,Fintype.card_fin]

/-- Any integral Smith diagonal in rank one has precisely these entries,
up to independent signs and a common permutation. -/
theorem rank_one_integral_unique (hc : 2 ≤ c) (hd : ∀ i, 0 < d i)
    (hP : ∀ i j, P i ∣ P j ∨ P j ∣ P i)
    (U V : (Fin c → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X]))
    (hUV : ∀ y j, U (pencil (rankOneBasis c) (W d 1) y) j = P j * V y j) :
    Fintype.card J = c ∧ ∃ a b : J, a ≠ b ∧ ∀ j,
      P j = rankOneFactor a b X (C (parameter d : ℤ)) j ∨
      P j = -rankOneFactor a b X (C (parameter d : ℤ)) j :=
  rankOne_basis_unique d (rankOneBasis_entry d) hc hd hP U V hUV

/-- In one color rank two has two basis diagrams. Their order is immaterial. -/
def dominoBasis : Basis (Fin 2) ℤ (Level 1 2) :=
  (Pi.basisFun ℤ (DiagramsAt 1 2)).reindex
    (Fintype.equivFinOfCardEq (by change ranks 1 2 = 2; simp))

variable (w : Fin 1 → ℕ)

theorem dominoBasis_entry (i j : Fin 2) :
    dominoBasis.repr (W w 2 (dominoBasis j)) i = (w 0 : ℤ) * w 0 := by
  rw [dominoBasis,Basis.repr_reindex_apply,Basis.reindex_apply,Pi.basisFun_repr,
    Pi.basisFun_apply]
  exact second_matrix w _ _

/-- The monic determinant in rank two for a single color. -/
theorem single_rank_two_pencil_det :
    (pencilMatrix dominoBasis (W w 2)).det = X * (X - C (2 * (w 0 : ℤ)^2)) ∧
    (pencilMatrix dominoBasis (W w 2)).det.Monic := by
  simpa [parameter,Fin.sum_univ_two,two_mul] using
    rankOne_det (fun _ : Fin 2 => w 0) (dominoBasis_entry w) (by decide)

/-- The one-color, rank-two pencil has eigenvalue `2 w₀²`. -/
theorem single_rank_two_rational_smith (hw : 0 < w 0) :
    ∃ U V : (Fin 2 → ℚ[X]) ≃ₗ[ℚ[X]] (Fin 2 → ℚ[X]), ∀ y,
      U (rationalMatrix dominoBasis (W w 2) *ᵥ y) 0 = V y 0 ∧
      U (rationalMatrix dominoBasis (W w 2) *ᵥ y) 1 =
        X * (X - C (2 * (w 0 : ℚ)^2)) * V y 1 := by
  obtain ⟨U,V,h⟩ := rankOne_rational_smith (fun _ : Fin 2 => w 0)
    (dominoBasis_entry w) (fun _ => hw) (show (0 : Fin 2) ≠ 1 from zero_ne_one)
  refine ⟨U,V,fun y => ?_⟩
  rw [h,h]
  simp [rankOneFactor,parameter,two_mul]

/-- Integral uniqueness for the same one-color pencil. -/
theorem single_rank_two_integral_unique (hw : 0 < w 0)
    (hP : ∀ i j, P i ∣ P j ∨ P j ∣ P i)
    (U V : (Fin 2 → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X]))
    (hUV : ∀ y j, U (pencil dominoBasis (W w 2) y) j = P j * V y j) :
    Fintype.card J = 2 ∧ ∃ a b : J, a ≠ b ∧ (P a = 1 ∨ P a = -1) ∧
      (P b = X * (X - C (2 * (w 0 : ℤ)^2)) ∨ P b = -(X * (X - C (2 * (w 0 : ℤ)^2)))) := by
  obtain ⟨hc,a,b,hab,h⟩ := rankOne_basis_unique (fun _ : Fin 2 => w 0)
    (dominoBasis_entry w) le_rfl (fun _ => hw) hP U V hUV
  refine ⟨hc,a,b,hab,?_,?_⟩
  · simpa [rankOneFactor] using h a
  simpa [rankOneFactor,hab.symm,parameter,Fin.sum_univ_two,two_mul] using h b

end Young
end Critical
