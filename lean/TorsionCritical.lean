import TorsionRanks
import TorsionEigen
import Mathlib.FieldTheory.Finiteness

/-!
# The critical matrix and its torsion rank

The free part of the critical cokernel has rank one. At a prime dividing
the differential parameter, its modular nullity agrees with that of the
Gram matrix. Subtracting the respective rational nullities proves (8).
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  [DecidableEq P] [DecidableEq V] [DecidableEq B]

/-- The analogue of the critical matrix at rank three. -/
def criticalMatrix (r : ℕ) (C : Matrix B V ℤ) : Matrix B B ℤ :=
  ((3 * r : ℕ) : ℤ) • (1 : Matrix B B ℤ) - C * Cᵀ

variable {r : ℕ} {D : Matrix V P ℤ} {C : Matrix B V ℤ} (h : Prefix r D C)

omit [Fintype B] [DecidableEq V] in
theorem critical_symm (r : ℕ) (C : Matrix B V ℤ) : (criticalMatrix r C).IsSymm := by
  simp [Matrix.IsSymm, criticalMatrix]

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem gram_symm (C : Matrix B V ℤ) : (C * Cᵀ).IsSymm := by
  simp [Matrix.IsSymm]

include h in
theorem critical_nullity :
    Module.finrank ℚ (LinearMap.ker (ratMat (criticalMatrix r C)).mulVecLin) = 1 := by
  have he : ratMat (criticalMatrix r C) =
      (3 * (r : ℚ)) • (1 : Matrix B B ℚ) - ratMat C * (ratMat C)ᵀ := by
    rw [← ratMat_transpose, ← ratMat_mul]
    ext i j
    rw [ratMat_apply, Matrix.sub_apply, ratMat_apply, criticalMatrix, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.smul_apply]
    simp [Matrix.one_apply]
  rw [he]
  have hr : (0 : ℚ) < r := Nat.cast_pos.mpr h.pos
  exact (Eigen.gram_top h (3 * (r : ℚ)) (by linarith)).trans (if_pos rfl)

include h in
/-- Explicit isomorphism splitting off exactly one copy of the integers. -/
theorem critical_free_part :
    Nonempty (Cok (criticalMatrix r C) ≃+
      (Fin 1 → ℤ) × TorCok (criticalMatrix r C)) := by
  let K := criticalMatrix r C
  obtain ⟨n, ⟨e⟩⟩ := Ranks.split (A := Cok K)
  letI := torCok_finite K
  letI := Ranks.rational_chars_trivial (TorCok K)
  have he := Ranks.split_dimension ℚ e
  rw [Module.finrank_zero_of_subsingleton (R := ℚ) (M := TorCok K →+ ℚ), add_zero] at he
  have hf := (Ranks.kernelChars ℚ K).finrank_eq
  rw [show Kᵀ = K from critical_symm r C, he] at hf
  have hn : n = 1 := hf.trans (critical_nullity h)
  rw [hn] at e
  exact ⟨e⟩

omit [DecidableEq V] [DecidableEq B] in
theorem gram_nullity (C : Matrix B V ℤ) (hC : Injective C.mulVecLin) :
    Fintype.card V + Module.finrank ℚ (LinearMap.ker (ratMat (C * Cᵀ)).mulVecLin) =
      Fintype.card B := by
  have hh : LinearMap.ker (ratMat (C * Cᵀ)).mulVecLin = LinearMap.ker (ratMat Cᵀ).mulVecLin := by
    rw [ratMat_mul, ratMat_transpose]
    simpa only [Matrix.transpose_transpose] using
      Matrix.ker_mulVecLin_transpose_mul_self (ratMat C)ᵀ
  have hf := LinearMap.finrank_range_add_finrank_ker (ratMat Cᵀ).mulVecLin
  rw [LinearMap.range_eq_top.2 (ratMat_transpose_surjective hC), finrank_top,
    Module.finrank_pi, Module.finrank_pi] at hf
  rwa [hh]

omit [DecidableEq V] in
theorem critical_modKernel (C : Matrix B V ℤ) (p : ℕ) (hp : p ∣ r) :
    modKernel p (criticalMatrix r C) = modKernel p (C * Cᵀ) := by
  have hzero : (r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hp
  have he : modMat p (criticalMatrix r C) = -modMat p (C * Cᵀ) := by
    ext i j
    rw [modMat_apply, Matrix.neg_apply, modMat_apply, criticalMatrix, Matrix.sub_apply,
      Matrix.smul_apply]
    simp [hzero]
  unfold modKernel
  rw [he]
  ext x
  simp [LinearMap.mem_ker]

include h in
theorem critical_sizes : Fintype.card V + 1 ≤ Fintype.card B := by
  obtain ⟨p, X, _, o, _, e, f, _⟩ := h.occurs
  have hv := Fintype.card_congr e
  have hb := Fintype.card_congr f
  rw [Fintype.card_fin] at hv hb
  rw [hv, hb]
  exact o.gap_floor 2

include h in
/-- Equation (8), for every differential prefix and every prime divisor of `r`. -/
theorem critical_rank (p : ℕ) [Fact p.Prime] (hp : p ∣ r) :
    pRank p (TorCok (criticalMatrix r C)) =
      Fintype.card B - Fintype.card V - 1 + pRank p (TorCok (C * Cᵀ)) := by
  have hk := symmetric_nullity p (criticalMatrix r C) (critical_symm _ _)
  rw [critical_nullity h, critical_modKernel C p hp, symmetric_nullity p _ (gram_symm C)] at hk
  have hg := gram_nullity C h.injective
  have hs := critical_sizes h
  omega

section Cardinal

variable (p : ℕ) [Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G]

theorem card_pRank :
    Nat.card G = p ^ pRank p G * Nat.card (times p G).range := by
  let S := (LinearMap.range (LinearMap.lsmul ℤ G (p : ℤ))).toAddSubgroup
  have hs : S = (times p G).range := by
    ext x
    change (∃ y : G, (p : ℤ) • y = x) ↔ (∃ y : G, p • y = x)
    simp only [natCast_zsmul]
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
  change Nat.card G = Nat.card (ModN G p) * Nat.card S at h
  letI : Finite (ModN G p) := Finite.of_surjective (ModN.mkQ p) (Submodule.mkQ_surjective _)
  letI : Fintype (ModN G p) := Fintype.ofFinite _
  rw [hs, Nat.card_eq_fintype_card (α := ModN G p),
    Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at h
  exact h

theorem elementary_pRank {s t : ℕ}
    (e : G ≃+ (Fin s → ZMod (p ^ 2)) × (Fin t → ZMod p)) : pRank p G = s + t := by
  have h := card_pRank (G := G) p
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (elementaryMultiple p e).toEquiv] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, ← pow_mul, ← pow_add] at h
  have he := (Nat.pow_right_inj (Fact.out (p := p.Prime)).one_lt).1 h
  omega

include h in
/-- The elementary targets give different critical ranks at fixed rank sizes. -/
theorem elementary_critical_rank (hp : p ∣ r) {k s : ℕ} (hs : s ≤ k)
    (f : Isometry (gramMarked C h.injective) (elementary p k s)) :
    pRank p (TorCok (criticalMatrix r C)) =
      Fintype.card B - Fintype.card V - 1 + (2 * k - s) := by
  letI := torCok_finite (C * Cᵀ)
  rw [critical_rank h p hp, elementary_pRank p f.toAddEquiv]
  omega

end Cardinal
end
end TorsionRealization
