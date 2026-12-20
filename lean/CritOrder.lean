import CritCritical

/-! # Order of the finite critical group -/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {p : ℕ → ℕ} {r n : ℕ} {F : ℤ[X]}

/-- The same gap occurs in as many factors as its value. -/
theorem prod_layers (p : ℕ → ℕ) (n : ℕ) (f : ℕ → ℕ) :
    (∏ a : Fin (maxGap p n), ∏ i ∈ levels p n a.val, f i) =
      ∏ i ∈ range (n+1), (f i) ^ gap p i := by
  simp only [levels, Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_filter, Finset.prod_const]
  change f i ^ (prefixSet (maxGap p n) (gap p i)).card = _
  rw [card_prefixSet (gap_le_maxGap p (Nat.lt_succ_iff.mp (mem_range.mp hi)))]

theorem prod_first_tail {b : ℕ} (hb : 0 < b) (f : ℕ → ℕ) :
    (∏ i : Fin b, f i.val) = f 0 * ∏ i : Fin (b-1), f (i.val+1) := by
  cases b with
  | zero => omega
  | succ b => exact Fin.prod_univ_succ (fun i : Fin (b+1) => f i.val)

theorem prod_nonzero (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ i ∈ s, if i = 0 then 1 else f i) = ∏ i ∈ s.erase 0, f i := by
  rw [← Finset.prod_erase s (a := 0) (f := fun i => if i = 0 then 1 else f i) (if_pos rfl)]
  exact Finset.prod_congr rfl fun _ h => if_neg (mem_erase.mp h).1

theorem factor_distance (r : ℕ) {i : ℕ} (hi : i ≤ n) :
    (rootAt r n i - (r : ℤ) * n).natAbs = r * i := by
  rw [rootAt, ← mul_sub, Nat.cast_sub hi, sub_right_comm, sub_self, zero_sub,
    Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]

theorem prod_distance {p : ℕ → ℕ} (hr : 0 < r)
    (hg : ∀ i ≤ n, 1 < r * i → 0 < gap p i) :
    (∏ i ∈ (levels p n 0).erase 0, r * i) = r ^ n * n.factorial := by
  have he : (∏ i ∈ (levels p n 0).erase 0, r * i) = ∏ i ∈ (range (n+1)).erase 0, r * i := by
    apply Finset.prod_subset
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨h₁,mem_range.mpr (Nat.lt_succ_of_le (mem_levels.mp h₂).1)⟩
    · intro i hi h
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
      have hle := Nat.lt_succ_iff.mp (mem_range.mp h₂)
      have hpos := Nat.mul_pos hr (Nat.pos_of_ne_zero h₁)
      have hnot : ¬ 1 < r * i := fun hi =>
        h (mem_erase.mpr ⟨h₁,mem_levels.mpr ⟨hle,hg i hle hi⟩⟩)
      omega
  rw [he, ← prod_nonzero,prod_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, mul_one]
  rw [prod_mul_distrib,prod_const,card_range]
  congr 1
  clear he hg
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ,ih,Nat.factorial_succ,mul_comm]

theorem criticalBlocks_order (hp : p 0 = 1) (hr : 0 < r)
    (hg : ∀ i ≤ n, 1 < r * i → 0 < gap p i) (h : TopValue r n F) :
    r ^ n * n.factorial * Nat.card (criticalBlocks p r n F) =
      ∏ j ∈ range n, (F.eval ((r : ℤ) * n) - F.eval ((r : ℤ) * j)).natAbs ^ gap p (n-j) := by
  let f := fun i => if i = 0 then 1 else ((centered r n F).eval (rootAt r n i)).natAbs
  have h₁ : r ^ n * n.factorial * Nat.card (Block (shortPoly p r n) (shortRelation r n F)) =
      ∏ i ∈ levels p n 0, f i := by
    rw [← prod_distance hr hg, shortPoly,block_card _ _ _ (h.short_ne p), ← prod_mul_distrib]
    unfold f
    rw [prod_nonzero]
    apply Finset.prod_congr rfl
    intro i hi
    rw [centered_factor,eval_mul,eval_sub,eval_X,eval_C,Int.natAbs_mul,
      factor_distance r (mem_levels.mp (mem_erase.mp hi).2).1]
  have h₂ : ∀ j, Nat.card (Block (levelPoly p r n (j+1)) (centered r n F)) =
      ∏ i ∈ levels p n (j+1), f i := by
    intro j
    rw [levelPoly,block_card _ _ _ (h.tail_ne hp j)]
    unfold f
    rw [prod_nonzero,erase_eq_of_notMem (by simp [gap_at_zero,hp])]
  have hmain : r ^ n * n.factorial * Nat.card (criticalBlocks p r n F) =
      ∏ i ∈ range (n+1), (f i) ^ gap p i := by
    rw [← prod_layers, prod_first_tail (maxGap_pos hp n) (fun a => ∏ i ∈ levels p n a, f i)]
    unfold criticalBlocks
    rw [Nat.card_prod, Nat.card_pi, ← mul_assoc, h₁]
    simp_rw [h₂]
  rw [hmain,prod_range_succ',show f 0 = 1 from if_pos rfl,one_pow,mul_one,
    ← Finset.prod_range_reflect (fun i => (f (i+1)) ^ gap p (i+1)) n]
  apply Finset.prod_congr rfl
  intro j hj
  have hlt := mem_range.mp hj
  rw [show n - 1 - j + 1 = n - j by omega]
  unfold f
  rw [if_neg (by omega), centered, eval_sub, eval_C, rootAt,
    show n - (n-j) = j by omega, ← Int.natAbs_neg (_ - _), neg_sub]

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M r)

/-- The product formula with the denominator cleared. -/
theorem critical_order (h₀ : ranks M 0 = 1) (hr : 0 < r) (h : TopValue r n F) :
    r ^ n * n.factorial * Nat.card (Submodule.torsion ℤ (Coker (criticalMatrix (S.W n) r n F))) =
      ∏ j ∈ range n, (F.eval ((r : ℤ) * n) - F.eval ((r : ℤ) * j)).natAbs ^
        gap (ranks M) (n-j) := by
  rw [Nat.card_congr (S.critical h₀ h).some.toEquiv]
  apply criticalBlocks_order h₀ hr _ h
  intro i _ hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hi; omega)
  have hbound := S.gap_bound h₀ hi0 (by simpa using hi)
  simpa [gap_at_zero,h₀] using hbound

end System
end Critical
