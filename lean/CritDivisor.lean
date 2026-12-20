import CritBounds

/-!
# The divisor of a matrix polynomial

For an arbitrary modulus, the largest cyclic polynomial suffices to test
whether every entry of a matrix polynomial is divisible by that modulus.
The local cyclic bases give the forward implication. The converse only
uses the integral annihilator.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {A : Type} [AddCommGroup A] {d : ℕ}

/-- A class killed by a multiplier congruent to one at each prime vanishes. -/
theorem zero_of_local_kill {x : A}
    (h : ∀ p : ℕ, p.Prime → ∃ a : ℤ, (p : ℤ) ∣ a - 1 ∧ a • x = 0) : x = 0 := by
  by_cases hx : addOrderOf x = 1
  · simpa using (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := 1)).mp (by rw [hx])
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx
  obtain ⟨a,ha,hax⟩ := h p hp
  exact False.elim (prime_not_dvd_congr_one hp ha
    (dvd_trans (Int.natCast_dvd_natCast.mpr hpx) (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hax)))

theorem divisible_neg (T : Module.End ℤ A) : DivisibleMap d (-T) ↔ DivisibleMap d T := by
  constructor <;> intro h x <;> obtain ⟨y,hy⟩ := h x <;> refine ⟨-y,?_⟩
  · rw [LinearMap.neg_apply] at hy
    rw [smul_neg,← hy, neg_neg]
  · rw [LinearMap.neg_apply,hy,smul_neg]

theorem CyclicAt.local_divisor [Module.Free ℤ A] [Module.Finite ℤ A]
    {ι : Type} [Fintype ι] {m : ℤ} {T : Module.End ℤ A} {P : ι → ℤ[X]} {v : ι → A}
    (H : CyclicAt m T P v) (hm : ¬m ∣ 1) {Q : ℤ[X]}
    (h : DivisibleMap d (aeval T Q)) (i : ι) :
    ∃ a : ℤ, m ∣ a - 1 ∧ a • reduction (AdjoinRoot (P i)) d (AdjoinRoot.mk (P i) Q) = 0 := by
  letI : ∀ i, Module.Free ℤ (AdjoinRoot (P i)) := fun i => (H.monic i).free_adjoinRoot
  letI : ∀ i, Module.Finite ℤ (AdjoinRoot (P i)) := fun i => (H.monic i).finite_adjoinRoot
  obtain ⟨_,g,a,ha,hg,_⟩ := H.spansMod.inverse hm H.rank_eq
  let x : Pieces P := fun _ => 1
  obtain ⟨y,hy⟩ := h (H.presentation x)
  have he : a • pieceAction P Q x = (d : ℤ) • g y := by
    rw [← hg,H.intertwines,hy,map_smul]
  have hi := congrFun he i
  simp only [Pi.smul_apply,pieceAction_apply,blockAction_apply,x,mul_one] at hi
  refine ⟨a,ha,?_⟩
  rw [← map_smul,reduction_eq_zero]
  exact ⟨_,hi.symm⟩

theorem divisor_of_annihilator {P Q : ℤ[X]} (hP : P.Monic) {T : Module.End ℤ A}
    (ha : aeval T P = 0) (hd : C (d : ℤ) ∣ Q %ₘ P) : DivisibleMap d (aeval T Q) := by
  obtain ⟨t,ht⟩ := hd
  have he := congrArg (aeval T) ht
  rw [modByMonic_eq_sub_mul_div _ hP,_root_.map_sub,_root_.map_mul,ha,zero_mul,
    sub_zero,_root_.map_mul] at he
  intro x
  rw [he,Module.End.mul_apply,apply_const]
  exact ⟨_,rfl⟩

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] {r n b : ℕ} (S : System M r) {s : Fin b → ℕ}

theorem map_divisor (h₀ : ranks M 0 = 1) (n d : ℕ) (Q : ℤ[X]) :
    DivisibleMap d (aeval (S.W n) Q) ↔ C (d : ℤ) ∣ Q %ₘ levelPoly (ranks M) r n 0 := by
  refine ⟨fun hd => ?_,divisor_of_annihilator (levelPoly_monic _ _ _ _) (S.annihilator h₀ n)⟩
  let P := levelPoly (ranks M) r n 0
  have hx : reduction (AdjoinRoot P) d (AdjoinRoot.mk P Q) = 0 := by
    apply zero_of_local_kill
    intro ℓ hℓ
    obtain ⟨_,H⟩ := S.cyclic_prime h₀ hℓ n (fun _ hi => gap_le_maxGap _ hi)
    exact H.local_divisor (Nat.prime_iff_prime_int.mp hℓ).not_dvd_one hd ⟨0,maxGap_pos h₀ n⟩
  obtain ⟨x,hx⟩ := (reduction_eq_zero _).mp hx
  have he := congrArg (AdjoinRoot.modByMonicHom (levelPoly_monic (ranks M) r n 0)) hx
  rw [map_smul,AdjoinRoot.modByMonicHom_mk,Polynomial.smul_eq_C_mul] at he
  exact ⟨_,he.symm⟩

/-- First Smith entry at all moduli, with no primality assumption. -/
theorem first_modulus (h₀ : ranks M 0 = 1) {F : ℤ[X]} (hb : 0 < b)
    (hs : Smith (criticalMatrix (S.W n) r n F) s) (d : ℕ) :
    d ∣ s ⟨0,hb⟩ ↔ reducePoly d (levelPoly (ranks M) r n 0) ∣
      reducePoly d (centered r n F) := by
  rw [hs.dvd_first hb,criticalMatrix_eq,divisible_neg,S.map_divisor h₀,← reducePoly_zero,
    reducePoly_apply,reducePoly_apply,reducePoly_apply,
    map_modByMonic _ (levelPoly_monic _ _ _ _),
    modByMonic_eq_zero_iff_dvd ((levelPoly_monic _ _ _ _).map _)]

include S in
omit [∀ n, Module.Free ℤ (M n)] in
theorem size_pos (h₀ : ranks M 0 = 1) (n : ℕ) : 0 < ranks M n := by
  have he : ranks M 0 ≤ ranks M n :=
    LinearMap.finrank_le_finrank_of_injective (S.raise_injective (Nat.zero_le n))
  omega

omit [∀ n, Module.Free ℤ (M n)] in
theorem smith_size_pos (h₀ : ranks M 0 = 1) {F : ℤ[X]}
    (hs : Smith (criticalMatrix (S.W n) r n F) s) : 0 < b :=
  lt_of_lt_of_eq (S.size_pos h₀ n) hs.diagonal.rank

end System
end Critical
