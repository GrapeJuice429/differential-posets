import TorsionCoordinates

/-!
# The symmetric numerator matrix and the complete set of relations

The orders of the cyclic factors kill the corresponding dual generators
modulo the marked subgroup. Thus the lift pairings have denominators dividing
the products of the orders. We derive (6) and prove that these relations
generate the entire kernel of the presentation.
-/

namespace TorsionRealization
noncomputable section

variable {ι G : Type*} [AddCommGroup G] {X : Marked G} {d : ι → ℕ}

private def numAux (n : ℕ) (a : QZ) (hn : 0 < n) (ha : n • a = 0) : ℤ :=
  (qz_numerator hn ha).choose

private theorem numAux_congr {n m : ℕ} {a b : QZ} {hn hm ha hb}
    (h : n = m) (h' : a = b) : numAux n a hn ha = numAux m b hm hb := by
  subst m b
  rfl

/-- Reducing a numerator modulo the given denominator preserves its class. -/
theorem qz_modEq {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (n : ℤ)]) :
    qz (a / (n : ℚ)) = qz (b / (n : ℚ)) := by
  rw [← zchar_int, ← zchar_int, (ZMod.intCast_eq_intCast_iff _ _ _).2 h]

namespace Lifts

variable (P : Lifts X d)

/-- Equation (5), with the first equation built into `Lifts.test`. -/
def HasNumerator (M : Matrix ι ι ℤ) : Prop :=
  ∀ i j, X.form (P.y i) (P.y j) = qz (M i j / ((d i : ℚ) * d j))

theorem exists_numerator (hd : ∀ i, 1 < d i) :
    ∃ M : Matrix ι ι ℤ, M.IsSymm ∧ P.HasNumerator M := by
  have hp (i j : ι) := Nat.mul_pos (Nat.zero_lt_of_lt (hd i)) (Nat.zero_lt_of_lt (hd j))
  let M : Matrix ι ι ℤ := Matrix.of fun i j =>
    numAux (d i * d j) (X.form (P.y i) (P.y j)) (hp i j) (P.pairing_killed i j)
  refine ⟨M, Matrix.IsSymm.ext fun i j => numAux_congr
    (hn := hp j i) (hm := hp i j) (ha := P.pairing_killed j i) (hb := P.pairing_killed i j)
    (Nat.mul_comm _ _) (X.symm _ _), ?_⟩
  intro i j
  rw [← Nat.cast_mul]
  exact (qz_numerator (hp i j) (P.pairing_killed i j)).choose_spec.symm

/-- The row of the numerator matrix considered in the marked subgroup. -/
def rowClass (d : ι → ℕ) (M : Matrix ι ι ℤ) (i : ι) : CyclicProd d :=
  fun j => (M i j : ZMod (d j))

variable {M : Matrix ι ι ℤ} (hd : ∀ i, 1 < d i) (hM : P.HasNumerator M)

include hd hM in
/-- Equation (6) in coordinates on the marked subgroup. -/
theorem relation (i : ι) : (d i : ℤ) • P.y i = P.E (rowClass d M i) := by
  let x : X.H := ⟨(d i : ℤ) • P.y i, by rw [natCast_zsmul]; exact P.multiple_mem i⟩
  have hx : P.coords x = rowClass d M i := by
    funext j
    apply zchar_injective (Nat.zero_lt_of_lt (hd j))
    rw [← P.test, X.symm]
    change X.form ((d i : ℤ) • P.y i) (P.y j) = zchar (d j) (M i j)
    rw [map_zsmul, AddMonoidHom.zsmul_apply, hM, zchar_int, ← map_zsmul, zsmul_eq_mul,
      Int.cast_natCast, ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr
        (Nat.zero_lt_of_lt (hd i)).ne')]
  rw [← hx, P.E_coords]

variable [Fintype ι]

/-- Reading a coefficient of a relation by pairing with a marked generator. -/
theorem present_test [DecidableEq ι] (x : CyclicProd d × (ι → ℤ)) (i : ι) :
    X.form (P.present x) (P.E (Pi.single i 1)) = zchar (d i) (x.2 i) := by
  rw [present_apply, map_add, AddMonoidHom.add_apply, P.E_E, zero_add, P.comb_pair,
    Finset.sum_eq_single i]
  · rw [P.test_E, Pi.single_eq_same, ← map_zsmul, zsmul_eq_mul, mul_one]
  · intro j _ hji
    rw [P.test_E, Pi.single_eq_of_ne hji, map_zero, smul_zero]
  · simp

include hd hM in
theorem present_reduce (x : CyclicProd d × (ι → ℤ)) (k : ι → ℤ)
    (hk : ∀ i, x.2 i = (d i : ℤ) * k i) :
    P.present x = P.E (x.1 + ∑ i, k i • rowClass d M i) := by
  rw [present_apply, linComb_apply, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hk, mul_comm, mul_smul, P.relation hd hM, map_zsmul]

include hd hM in
/-- Exactness of the integral presentation. After reducing the cyclic
coordinates of the marked subgroup, there are no further relations. -/
theorem present_kernel (x : CyclicProd d × (ι → ℤ)) :
    P.present x = 0 ↔ ∃ k : ι → ℤ, (∀ i, x.2 i = (d i : ℤ) * k i) ∧
      x.1 + ∑ i, k i • rowClass d M i = 0 := by
  classical
  constructor
  · intro hx
    have hdiv (i : ι) : (d i : ℤ) ∣ x.2 i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      apply zchar_injective (Nat.zero_lt_of_lt (hd i))
      rw [← P.present_test, hx, map_zero, map_zero, AddMonoidHom.zero_apply]
    choose k hk using hdiv
    exact ⟨k, hk, P.E_injective (by rw [← P.present_reduce hd hM x k hk, hx, map_zero])⟩
  · rintro ⟨k, hk, he⟩
    rw [P.present_reduce hd hM x k hk, he, map_zero]

end Lifts
end
end TorsionRealization
