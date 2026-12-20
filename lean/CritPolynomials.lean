import CritSystem
import CritLift

/-!
# The cyclic polynomials of a split differential system

Indices `a` are zero based: `levelPoly p r n a` is the paper's `P_{a+1}`.
We index roots by their ranks of origin `i`, so the root on rank `n` is
`r * (n-i)`. This convention makes the induction a translation followed by
a single new layer of roots at zero.
-/

noncomputable section
namespace Critical
open Module LinearMap Polynomial Finset

/-- Largest rank gap up to and including rank `n`. -/
def maxGap (p : ℕ → ℕ) (n : ℕ) : ℕ := (range (n+1)).sup (gap p)

/-- Birth ranks contributing to the given polynomial. -/
def levels (p : ℕ → ℕ) (n a : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun i => a < gap p i

/-- The root born on rank `i`, as seen on rank `n`. -/
def rootAt (r n i : ℕ) : ℤ := (r : ℤ) * ((n - i : ℕ) : ℤ)

/-- The nested monic factors in descending divisibility order. -/
def levelPoly (p : ℕ → ℕ) (r n a : ℕ) : ℤ[X] :=
  ∏ i ∈ levels p n a, (X - C (rootAt r n i))

variable {p : ℕ → ℕ} {r n i j a b : ℕ}

@[simp] theorem mem_levels : i ∈ levels p n a ↔ i ≤ n ∧ a < gap p i := by
  simp [levels, Nat.lt_succ_iff]

theorem gap_le_maxGap (p : ℕ → ℕ) (h : i ≤ n) : gap p i ≤ maxGap p n :=
  Finset.le_sup (f := gap p) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem maxGap_pos (hp : p 0 = 1) (n : ℕ) : 0 < maxGap p n := by
  have h := gap_le_maxGap p (Nat.zero_le n)
  simpa [gap_at_zero,hp] using h

theorem maxGap_le {t : ℕ} (h : ∀ i ≤ n, gap p i ≤ t) : maxGap p n ≤ t :=
  Finset.sup_le fun i hi => h i (Nat.lt_succ_iff.mp (mem_range.mp hi))

@[simp] theorem rootAt_zero (r n : ℕ) : rootAt r n 0 = (r : ℤ) * n := by simp [rootAt]
@[simp] theorem rootAt_self (r n : ℕ) : rootAt r n n = 0 := by simp [rootAt]

theorem rootAt_succ (r : ℕ) (h : i ≤ n) : rootAt r (n+1) i = r + rootAt r n i := by
  unfold rootAt
  rw [show n+1-i = n-i+1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]

theorem levelPoly_monic (p : ℕ → ℕ) (r n a : ℕ) : (levelPoly p r n a).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem levelPoly_degree (p : ℕ → ℕ) (r n a : ℕ) :
    (levelPoly p r n a).natDegree = (levels p n a).card := by
  rw [levelPoly, natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]

theorem levelPoly_dvd (p : ℕ → ℕ) (r n : ℕ) (h : i ≤ j) :
    levelPoly p r n j ∣ levelPoly p r n i := by
  apply Finset.prod_dvd_prod_of_subset
  intro k hk
  rw [mem_levels] at hk ⊢
  exact ⟨hk.1, lt_of_le_of_lt h hk.2⟩

theorem levelPoly_root (r : ℕ) (h : i ≤ n) (ha : a < gap p i) :
    X - C (rootAt r n i) ∣ levelPoly p r n a :=
  Finset.dvd_prod_of_mem _ (mem_levels.mpr ⟨h,ha⟩)

theorem levelPoly_trivial (r : ℕ) (h : maxGap p n ≤ a) : levelPoly p r n a = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  obtain ⟨hi,ha⟩ := mem_levels.mp hi
  exact False.elim (ha.not_ge (le_trans (gap_le_maxGap p hi) h))

theorem levelPoly_zero (p : ℕ → ℕ) (r a : ℕ) :
    levelPoly p r 0 a = if a < p 0 then X else 1 := by
  simp [levelPoly, levels, Finset.prod_filter, gap_at_zero]

theorem levelPoly_succ (p : ℕ → ℕ) (r n a : ℕ) :
    levelPoly p r (n+1) a =
      (levelPoly p r n a).comp (X - C (r : ℤ)) *
        if a < gap p (n+1) then X else 1 := by
  unfold levelPoly levels
  rw [prod_filter, prod_range_succ, prod_filter, Polynomial.prod_comp, rootAt_self, map_zero, sub_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  by_cases h : a < gap p k
  · rw [if_pos h, if_pos h, Polynomial.sub_comp, X_comp, C_comp, sub_sub, ← map_add,
      rootAt_succ r (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  · rw [if_neg h, if_neg h, one_comp]

/-- The family resulting from one application of the lifting lemma. -/
theorem levelPoly_step (p : ℕ → ℕ) (r n b : ℕ) :
    extendPolys (prefixSet b (gap p (n+1)))
      (fun i => (levelPoly p r n i.val).comp (X - C (r : ℤ))) =
      (fun i : Fin b => levelPoly p r (n+1) i.val) := by
  funext i
  simp only [levelPoly_succ, extendPolys, mem_prefixSet]
  split <;> simp

section Bottom

variable {A : Type} [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]

theorem cyclic_bottom (p : ℕ → ℕ) (hp : p 0 = 1) (hA : finrank ℤ A = 1)
    (r : ℕ) (m : ℤ) (hb : 0 < b) :
    ∃ v : Fin b → A, CyclicAt m 0 (fun i => levelPoly p r 0 i.val) v := by
  let o : Fin b := ⟨0,hb⟩
  let e : ℤ ≃ₗ[ℤ] A := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_self, hA])
  let v := fun i : Fin b => if i = o then e 1 else 0
  have hP : ∀ i : Fin b, levelPoly p r 0 i.val = if i = o then X else 1 := by
    intro i
    rw [levelPoly_zero,hp]
    have he : i.val < 1 ↔ i = o := by
      rw [Nat.lt_one_iff]
      exact ⟨fun h => Fin.ext h, fun h => by subst i; rfl⟩
    simp only [he]
  refine ⟨v,fun i => levelPoly_monic _ _ _ _, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem o (mem_univ o), hP, if_pos rfl, natDegree_X, hA]
    intro i _ hi
    rw [hP,if_neg hi,natDegree_one]
  · intro i
    by_cases hi : i = o
    · rw [hP,if_pos hi,aeval_X,LinearMap.zero_apply]
    · simp [v,hi]
  · intro y
    refine ⟨fun _ => C (e.symm y), 0, ?_⟩
    rw [smul_zero, add_zero, Finset.sum_eq_single_of_mem o (mem_univ o)]
    · rw [apply_const, show v o = e 1 from if_pos rfl, ← map_smul, smul_eq_mul, mul_one,
        LinearEquiv.apply_symm_apply]
    · intro i _ hi
      simp [v,hi]

end Bottom

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M r)

include S in
omit [∀ n, Module.Free ℤ (M n)] in
theorem rank_step (n : ℕ) : ranks M n + gap (ranks M) (n+1) = ranks M (n+1) := by
  have h : ranks M n ≤ ranks M (n+1) :=
    LinearMap.finrank_le_finrank_of_injective (S.up_injective n)
  exact Nat.add_sub_of_le h

omit [∀ n, Module.Free ℤ (M n)] in
theorem complement_rank (n : ℕ) :
    finrank ℤ (Complement (S.U n)) = gap (ranks M) (n+1) := by
  have h := complement_size (S.up_injective n)
  rw [gap_at_succ, ranks, ranks, ← h, Nat.add_sub_cancel]

omit [∀ n, Module.Free ℤ (M n)] [∀ n, Module.Finite ℤ (M n)] in
theorem shift (n : ℕ) {b : ℕ} {m : ℤ} {v : Fin b → M n}
    (H : CyclicAt m (S.W n) (fun i => levelPoly (ranks M) r n i.val) v) :
    CyclicAt m ((S.D n).comp (S.U n))
      (fun i => (levelPoly (ranks M) r n i.val).comp (X - C (r : ℤ))) v := by
  rw [S.DU]
  exact H.shift r

/-- Prime-local cyclic bases, allowing an arbitrary common upper bound on the gap. -/
theorem cyclic_prime (h₀ : ranks M 0 = 1) {ℓ : ℕ} (hℓ : ℓ.Prime) (n : ℕ)
    {b : ℕ} (hb : ∀ i ≤ n, gap (ranks M) i ≤ b) :
    ∃ v : Fin b → M n, CyclicAt ℓ (S.W n) (fun i => levelPoly (ranks M) r n i.val) v := by
  induction n with
  | zero =>
    have hb' : 0 < b := by simpa [gap_at_zero,h₀] using hb 0 le_rfl
    exact cyclic_bottom _ h₀ h₀ _ _ hb'
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (fun i hi => hb i (Nat.le_succ_of_le hi))
    have hc : ∀ i j : Fin b, i ≤ j →
        (levelPoly (ranks M) r n j.val).comp (X - C (r : ℤ)) ∣
        (levelPoly (ranks M) r n i.val).comp (X - C (r : ℤ)) :=
      fun _ _ hij => (compRingHom (X - C (r : ℤ))).map_dvd (levelPoly_dvd _ _ _ hij)
    have h := (S.shift n hv).lift_prime hℓ (S.split n) (S.onto n) hc
      (by rw [S.complement_rank]; exact hb _ le_rfl)
    rw [S.complement_rank, levelPoly_step] at h
    exact h

/-- Full integral cokernel, including singular polynomial evaluations. -/
theorem blocks (h₀ : ranks M 0 = 1) (n : ℕ) (Q : ℤ[X]) :
    Nonempty (Coker (aeval (S.W n) Q) ≃ₗ[ℤ]
      (∀ i : Fin (maxGap (ranks M) n), Block (levelPoly (ranks M) r n i.val) Q)) :=
  blocks_of_local (fun _ hℓ => S.cyclic_prime h₀ hℓ n (fun _ hi => gap_le_maxGap _ hi)) Q

end System
end Critical
