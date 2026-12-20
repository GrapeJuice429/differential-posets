import SmallAnnihilation
import TorsionRankOne

/-!
# Integral label vectors and their norms

The two incidence products of a modular solution both vanish modulo the
modulus. The integer differential identity then gives a square divisibility
for the integral lift. At twelve this is enough to split the ternary pairing.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

namespace Prefix
open Small
variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] [DecidableEq P] [DecidableEq V]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} {r n : ℕ} (h : Prefix r D C)

include h

theorem star_kernel {a : V → ZMod n} (ha : (ofPrefix h).Solution a) :
    a ∈ modKernel n Dᵀ := by
  rw [LinearMap.mem_ker]
  funext i
  have hs := ha.star_zero i
  change ∑ e ∈ Finset.univ.filter (fun e => D e i = 1), a e = 0 at hs
  rw [Finset.sum_filter] at hs
  rw [mulVecLin_apply]
  change ∑ e, (D e i : ZMod n) * a e = 0
  apply Eq.trans _ hs
  apply Finset.sum_congr rfl
  intro e _
  have hD : D e i = 0 ∨ D e i = 1 := by
    have hh := h.lines e i
    unfold ratInc at hh
    exact_mod_cast hh
  rcases hD with he | he <;> simp [he]

theorem norm_identity (v : V → ℤ) :
    (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = (Dᵀ *ᵥ v) ⬝ᵥ (Dᵀ *ᵥ v) + r * RankOne.norm v := by
  have hC : v ⬝ᵥ (Cᵀ * C) *ᵥ v = (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hD : v ⬝ᵥ (D * Dᵀ) *ᵥ v = (Dᵀ *ᵥ v) ⬝ᵥ (Dᵀ *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [← hC, h.integer_gram, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hD]
  rfl

theorem norm_dvd (v : V → ℤ) (ha : (ofPrefix h).Solution (modVec n v)) :
    (n : ℤ) ^ 2 ∣ (r : ℤ) * RankOne.norm v := by
  obtain ⟨w, hw⟩ := (modKernel_mem n C v).mp ((solution_kernel_iff h n _).mp ha)
  obtain ⟨z, hz⟩ := (modKernel_mem n Dᵀ v).mp (h.star_kernel ha)
  rw [mulVecLin_apply] at hw hz
  have ht := h.norm_identity v
  rw [hw, hz, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul] at ht
  simp only [nsmul_eq_mul] at ht
  refine ⟨w ⬝ᵥ w - z ⬝ᵥ z, ?_⟩
  linear_combination -ht

omit h in
theorem twelve_ternary_pairing (h : Prefix 12 D C) (e : Cok Cᵀ ≃+ ZMod 3) :
    Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 3 (by decide) 0)) := by
  obtain ⟨v, hv⟩ := modVec_surjective 3 (fun i => e (cls C i))
  have hs : (ofPrefix h).Solution (modVec 3 v) := hv.symm ▸ h.labeled e
  have hd := h.norm_dvd v hs
  norm_num at hd
  exact RankOne.odd_plane C h.injective e v (fun i => congrFun hv i)
    (by decide) (by decide) (by norm_num; omega)

end Prefix
end
end TorsionRealization
