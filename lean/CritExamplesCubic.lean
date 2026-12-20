import CritExamplesBase

/-!
# The degree-three example

In both ranks the shortened presentation reduces to a monic quadratic
and a linear relation. All coefficients and orders are calculated here
over the integers.
-/

namespace Critical.Examples
open Polynomial Finset
noncomputable section

variable {P Q : ℤ[X]} {a b : ℤ} {u v : ℕ}

theorem block_divisor (hp : P.Monic) (Q : ℤ[X]) (d : ℕ) :
    DivisibleMap d (blockAction P Q) ↔ C (d:ℤ) ∣ Q %ₘ P := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h 1
    rw [blockAction_apply, mul_one] at hy
    have he := congrArg (AdjoinRoot.modByMonicHom hp) hy
    rw [map_smul, AdjoinRoot.modByMonicHom_mk, smul_eq_C_mul] at he
    exact ⟨_,he⟩
  · rintro ⟨R,hr⟩ x
    have he := AdjoinRoot.mk_leftInverse hp (AdjoinRoot.mk P Q)
    rw [AdjoinRoot.modByMonicHom_mk, hr, C_mul', map_zsmul] at he
    exact ⟨AdjoinRoot.mk P R * x, by rw [blockAction_apply, ← he, smul_mul_assoc]⟩

theorem linear_remainder (hp : P.Monic) (hd : P.natDegree = 2)
    (hr : P ∣ Q - (C a + C b * X)) : Q %ₘ P = C a + C b * X := by
  rw [modByMonic_eq_of_dvd_sub hp hr]
  apply (modByMonic_eq_self_iff hp).mpr
  apply degree_lt_degree
  rw [hd]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  · simp
  · exact lt_of_le_of_lt (natDegree_mul_le) (by simp)

theorem linear_gcd {d : ℕ} :
    C (d:ℤ) ∣ C a + C b * X ↔ d ∣ Nat.gcd a.natAbs b.natAbs := by
  rw [Nat.dvd_gcd_iff, ← Int.natCast_dvd, ← Int.natCast_dvd]
  constructor
  · intro h
    rw [C_dvd_iff_dvd_coeff] at h
    have hb := h 1
    rw [coeff_add, coeff_C, if_neg (by decide), zero_add, coeff_C_mul, coeff_X_one, mul_one] at hb
    exact ⟨by simpa using h 0, hb⟩
  · rintro ⟨ha,hb⟩
    exact dvd_add (C.map_dvd ha) (dvd_mul_of_dvd_left (C.map_dvd hb) _)

theorem nonsplit (hp : P.Monic) (hd : P.natDegree = 2)
    (hr : P ∣ Q - (C a + C b * X))
    (hu : Nat.gcd a.natAbs b.natAbs = u) (hu' : 0 < u)
    (hv : Nat.card (Block P Q) = u*v) :
    Nonempty (Block P Q ≃ₗ[ℤ] ZMod u × ZMod v) := by
  letI := hp.free_adjoinRoot
  letI := hp.finite_adjoinRoot
  have h := smith_exists (blockAction P Q)
  rw [finrank_piece hp,hd] at h
  obtain ⟨s,hs⟩ := h
  have hh (d : ℕ) : d ∣ s 0 ↔ d ∣ u := by
    change d ∣ s ⟨0,by decide⟩ ↔ _
    rw [hs.dvd_first, block_divisor hp, linear_remainder hp hd hr, linear_gcd, hu]
  have h₀ : s 0 = u := Nat.dvd_antisymm ((hh _).mp (dvd_refl _)) ((hh _).mpr (dvd_refl _))
  let e := (block_cokernel _ _).some.symm.trans hs.cokernel.some
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, Fin.prod_univ_two, Nat.card_zmod, Nat.card_zmod,
    h₀] at hv
  have h₁ := Nat.eq_of_mul_eq_mul_left hu' hv
  rw [← h₀, ← h₁]
  exact ⟨e.trans (LinearEquiv.piFinTwo _ _)⟩

theorem scalar_block (hp : P.Monic) (d : ℕ) :
    Nonempty (Block P (P - C (d:ℤ)) ≃ₗ[ℤ] (Fin P.natDegree → ZMod d)) := by
  have he : blockAction P (P - C (d:ℤ)) = -(LinearMap.lsmul ℤ (AdjoinRoot P) d) := by
    ext x
    change AdjoinRoot.mk P (P-C (d:ℤ)) * x = -((d:ℤ) • x)
    rw [_root_.map_sub, AdjoinRoot.mk_self, zero_sub, neg_mul, AdjoinRoot.mk_C, zsmul_eq_mul,
      _root_.map_natCast, Int.cast_natCast]
  have hc := block_cokernel P (P-C (d:ℤ))
  unfold Coker at hc
  rw [he,LinearMap.range_neg] at hc
  have ht : Nonempty (ModN ℤ d ≃ₗ[ℤ] ZMod d) := by
    have hz := mod_zmod d 0
    rw [Nat.gcd_zero_right] at hz
    exact hz
  exact ⟨hc.some.symm.trans ((modEquiv (AdjoinRoot.powerBasisAux' hp).equivFun d).trans
    ((modPi _ _).trans (LinearEquiv.piCongrRight fun _ => ht.some)))⟩

end
end Critical.Examples
