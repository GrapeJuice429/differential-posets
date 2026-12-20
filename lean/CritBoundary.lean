import CritDivisor
import TowerNormal

/-!
# The symmetric-group boundary

When the only vanishing gap is the one in rank one, the largest cyclic
polynomial is the difference of two falling powers. We prove the first
Smith entry formula by extracting coefficients in the falling basis,
working over the integers throughout.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {p : ℕ → ℕ} {n k d r b : ℕ} {F Q : ℤ[X]} {c : ℕ → ℕ}

theorem falling_monic (r k : ℕ) : (falling r k).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

@[simp] theorem falling_degree (r k : ℕ) : (falling r k).natDegree = k := by
  rw [falling,natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one]

theorem monic_remainder (hF : F.Monic) (hQ : Q.Monic) (he : F.natDegree = Q.natDegree) :
    F %ₘ Q = F - Q := by
  have hd : F.degree = Q.degree := by
    rw [degree_eq_natDegree hF.ne_zero,degree_eq_natDegree hQ.ne_zero,he]
  have hlt : (F - Q).degree < Q.degree :=
    lt_of_lt_of_eq (degree_sub_lt hd hF.ne_zero (hF.trans hQ.symm)) hd
  have hrem := (modByMonic_eq_self_iff hQ).mpr hlt
  rwa [sub_modByMonic, (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_refl _),sub_zero] at hrem

/-- A constant adjustment has no effect on the positive falling coefficients. -/
theorem dvd_falling_sum (r n : ℕ) (c : ℕ → ℕ) (z : ℤ) (hd : C (d : ℤ) ∣
    (∑ i ∈ range n, C (c i : ℤ) * falling r i) - C z) :
    ∀ i ∈ Ico 1 n, d ∣ c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    have hc : d ∣ c n := by
      have hh := (C_dvd_iff_dvd_coeff _ _).mp hd n
      have hz : (∑ i ∈ range n, C (c i : ℤ) * falling r i).coeff n = 0 := by
        rw [finset_sum_coeff]
        apply sum_eq_zero
        intro i hi
        rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by simpa using mem_range.mp hi
          : (falling r i).natDegree < n),mul_zero]
      have ht : (falling r n).coeff n = 1 := by
        simpa only [falling_degree] using (falling_monic r n).coeff_natDegree
      rw [sum_range_succ,coeff_sub,coeff_add,hz,zero_add,coeff_C_mul,ht,mul_one,
        coeff_C,if_neg hn,sub_zero,Int.natCast_dvd_natCast] at hh
      exact hh
    have hcn : C (d : ℤ) ∣ C (c n : ℤ) := C.map_dvd (Int.natCast_dvd_natCast.mpr hc)
    have hx := dvd_sub hd (dvd_mul_of_dvd_left hcn (falling r n))
    rw [sum_range_succ,sub_right_comm,add_sub_cancel_right] at hx
    intro i hi
    by_cases he : i = n
    · exact he.symm ▸ hc
    · obtain ⟨hi,hii⟩ := mem_Ico.mp hi
      exact ih hx i (mem_Ico.mpr ⟨hi,by omega⟩)

theorem centered_dvd (r n k d : ℕ) (c : ℕ → ℕ) :
    C (d : ℤ) ∣ centered r n (∑ i ∈ range k, C (c i : ℤ) * falling r i) ↔
      ∀ i ∈ Ico 1 k, d ∣ c i := by
  constructor
  · apply dvd_falling_sum
  intro h
  cases k with
  | zero => simp [centered]
  | succ k =>
    have hs : C (d : ℤ) ∣ ∑ i ∈ Ico 1 (k+1), C (c i : ℤ) * falling r i := by
      apply Finset.dvd_sum
      intro i hi
      exact dvd_mul_of_dvd_left (C.map_dvd (Int.natCast_dvd_natCast.mpr (h i hi))) _
    have he := (evalRingHom ((r : ℤ)*n)).map_dvd hs
    change (C (d : ℤ)).eval _ ∣ Polynomial.eval _ _ at he
    rw [eval_C] at he
    rw [centered,← sum_range_add_sum_Ico _ (by omega : 1 ≤ k+1)]
    simp only [sum_range_one,falling_zero,mul_one,eval_add,eval_C,_root_.map_add,
      add_sub_add_left_eq_sub]
    exact dvd_sub hs (C.map_dvd he)

/-- The missing root in the first polynomial is `n-1`. -/
theorem boundary_poly (hp : p 0 = 1) (h₁ : gap p 1 = 0)
    (hg : ∀ j, 2 ≤ j → j ≤ n → 0 < gap p j) (hn : 2 ≤ n) :
    levelPoly p 1 n 0 = (X - C (n : ℤ)) * falling 1 (n-1) := by
  have he : levels p n 0 = insert 0 (Ico 2 (n+1)) := by
    ext i
    rw [mem_levels,mem_insert,mem_Ico]
    constructor
    · rintro ⟨hi,hi'⟩
      have h : i ≠ 1 := fun hi => by subst i; omega
      omega
    · rintro (rfl|hi)
      · simp [gap_at_zero,hp]
      · exact ⟨by omega,hg i hi.1 (by omega)⟩
  rw [levelPoly,he,prod_insert (by simp),rootAt_zero,Nat.cast_one,one_mul,
    prod_Ico_eq_prod_range,show n+1-2 = n-1 by omega,falling,
    ← prod_range_reflect (fun i => X-C ((↑(1:ℕ):ℤ)*i)) (n-1)]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [rootAt,show n-(2+i) = n-1-1-i by omega,Nat.cast_one]

theorem boundary_difference (hn : 1 ≤ n) :
    (X - C (n : ℤ)) * falling 1 (n-1) = falling 1 n - falling 1 (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one,falling_succ,Nat.cast_one,one_mul,Nat.cast_succ,
      _root_.map_add,_root_.map_one]
    ring

/-- The leading coefficient of the next-to-last power gains one. -/
def boundaryCoeff (n : ℕ) (c : ℕ → ℕ) (i : ℕ) := if i = n-1 then c i + 1 else c i

theorem boundary_normal (hn : 1 ≤ n) (hc : c n = 1)
    (he : F = ∑ i ∈ range (n+1), C (c i : ℤ) * falling 1 i) :
    F - (X-C (n : ℤ)) * falling 1 (n-1) =
      ∑ i ∈ range n, C (boundaryCoeff n c i : ℤ) * falling 1 i := by
  rw [he,sum_range_succ,hc,Nat.cast_one,_root_.map_one,one_mul,boundary_difference hn,
    sub_sub_eq_add_sub,add_right_comm,add_sub_cancel_right]
  have hf : ∀ i, C (boundaryCoeff n c i : ℤ) * falling 1 i =
      C (c i : ℤ) * falling 1 i + if i = n-1 then falling 1 (n-1) else 0 := by
    intro i
    by_cases hi : i = n-1
    · simp [boundaryCoeff,hi,add_mul]
    · simp [boundaryCoeff,hi]
  simp_rw [hf]
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega))]

theorem boundary_dvd (hn : 2 ≤ n) (c : ℕ → ℕ) :
    (∀ i ∈ Ico 1 n, d ∣ boundaryCoeff n c i) ↔ d ∣ boundaryGcd n c := by
  rw [boundaryGcd,Nat.dvd_gcd_iff,Finset.dvd_gcd_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hi,hii⟩ := mem_Ico.mp hi
      have he := h i (mem_Ico.mpr ⟨hi,by omega⟩)
      rwa [boundaryCoeff,if_neg (by omega)] at he
    · simpa [boundaryCoeff] using h (n-1) (mem_Ico.mpr (by omega))
  · rintro ⟨h₁,h₂⟩ i hi
    obtain ⟨hi,hii⟩ := mem_Ico.mp hi
    by_cases he : i = n-1
    · simpa [boundaryCoeff,he] using h₂
    · rw [boundaryCoeff,if_neg he]
      exact h₁ i (mem_Ico.mpr ⟨hi,by omega⟩)

theorem boundaryGcd_pos (n : ℕ) (c : ℕ → ℕ) : 0 < boundaryGcd n c :=
  Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M 1) {s : Fin b → ℕ}

/-- Formula (3), with the normal coefficients exposed. -/
theorem boundary_first (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0)
    (hn : 2 ≤ n) (hF : F.Monic) (hk : F.natDegree = n) (hc : c n = 1)
    (he : F = ∑ i ∈ range (n+1), C (c i : ℤ) * falling 1 i)
    (hs : Smith (criticalMatrix (S.W n) 1 n F) s) :
    s ⟨0,S.smith_size_pos h₀ hs⟩ = boundaryGcd n c := by
  have hg : ∀ j, 2 ≤ j → j ≤ n → 0 < gap (ranks M) j := by
    intro j hj _
    have hl := S.gap_bound h₀ (by omega : 0 < j) (by omega)
    simpa [gap_at_zero,h₀] using hl
  let P := levelPoly (ranks M) 1 n 0
  have hP : P = (X-C (n : ℤ)) * falling 1 (n-1) := boundary_poly h₀ h₁ hg hn
  have hp : (centered 1 n F).Monic := centered_monic hF (by omega) _ _
  have hh : (centered 1 n F).natDegree = P.natDegree := by
    rw [centered_degree,hk,hP,natDegree_mul (monic_X_sub_C _).ne_zero (falling_monic _ _).ne_zero,
      natDegree_X_sub_C,falling_degree]
    omega
  have ha : centered 1 n F - P = centered 1 n (F-P) := by
    have hz : P.eval ((↑(1:ℕ):ℤ)*n) = 0 := by simp [hP]
    rw [centered,centered,eval_sub,hz,sub_zero,sub_right_comm]
  have hd : ∀ d, d ∣ s ⟨0,S.smith_size_pos h₀ hs⟩ ↔ d ∣ boundaryGcd n c := by
    intro d
    rw [hs.dvd_first,criticalMatrix_eq,divisible_neg,S.map_divisor h₀,
      monic_remainder hp (levelPoly_monic _ _ _ _) hh,ha,hP,
      boundary_normal (by omega) hc he,centered_dvd,boundary_dvd hn]
  exact Nat.dvd_antisymm ((hd _).mp (dvd_refl _)) ((hd _).mpr (dvd_refl _))

theorem boundary_word (h₀ : ranks M 0 = 1) (h₁ : gap (ranks M) 1 = 0)
    (hn : 2 ≤ n) (w : Walk n n) (hw : w.downs = n)
    (hs : Smith (criticalMatrix (S.W n) 1 n (w.poly 1)) s) :
    ∃ c : ℕ → ℕ, c n = 1 ∧
      w.poly 1 = ∑ i ∈ range (n+1), C (c i : ℤ) * falling 1 i ∧
      s ⟨0,S.smith_size_pos h₀ hs⟩ = boundaryGcd n c ∧
      (unitCount s = 0 ↔ 1 < boundaryGcd n c) := by
  obtain ⟨c,hc,he⟩ := w.normal 1
  rw [hw] at hc he
  have heq := S.boundary_first h₀ h₁ hn (w.monic _) ((w.natDegree_poly _).trans hw) hc he hs
  refine ⟨c,hc,he,heq,?_⟩
  rw [hs.chain.unitCount_zero (S.smith_size_pos h₀ hs),heq]
  have := boundaryGcd_pos n c
  omega

end System
end Critical
