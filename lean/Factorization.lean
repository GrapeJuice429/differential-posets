import System

/-! Orthogonal expansion of the rank sums with respect to primitive vectors. -/
namespace Differential
open Finset

variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℚ W] (S : System r W)

private def prim : ℕ → W
  | 0 => S.F 0
  | n+1 => S.F (n+1) -
     ∑ j ∈ range (n+1), weights r (j+1) • (S.U^(j+1)) (prim (n-j))
termination_by n => n
decreasing_by omega

private lemma expand (n : ℕ) :
    S.F n = ∑ j ∈ range (n+1), weights r j • (S.U^j) (prim S (n-j)) := by
  cases n with
  | zero => simp [weight_zero, prim]
  | succ n =>
    rw [sum_range_succ' _ (n+1)]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, weight_zero, pow_zero,
      Module.End.one_apply, one_smul, prim.eq_2]
    abel

private lemma lower {v : W} (hv : S.D v = 0) (j : ℕ) :
    S.D ((S.U^(j+1)) v) = (((j:ℚ) + 1) * r) • (S.U^j) v := by
  induction j with
  | zero => simp [S.comm, hv]
  | succ j ih =>
    rw [pow_succ' S.U (j+1), Module.End.mul_apply, S.comm, ih, map_smul,
        ← Module.End.mul_apply, ← pow_succ']
    push_cast
    module

private def prevW (r : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => weights r n

private lemma w_rec (hr : 0 < r) (j : ℕ) :
    weights r (j+1) * (((j:ℚ) + 1) * r) = (r:ℚ) * weights r j + prevW r j := by
  cases j with
  | zero => simp [weight_zero, weight_one, prevW]
  | succ j =>
    have hr' : 0 < (r:ℚ) := by exact_mod_cast hr
    have hj : 0 < (j:ℚ)+2 := by positivity
    rw [weight_step, prevW, Nat.cast_succ, add_assoc, one_add_one_eq_two]
    field_simp

private lemma prev_sum (n : ℕ) :
    (∑ j ∈ range (n+1), prevW r j • (S.U^j) (prim S (n-j))) =
        S.D (S.F (n+1)) - (r:ℚ) • S.F n := by
  cases n with
  | zero => simp [prevW, S.down_one]
  | succ n =>
    rw [S.down_succ, add_sub_cancel_left, sum_range_succ' _ (n+1), expand S n, map_sum]
    simp only [Nat.succ_sub_succ_eq_sub, prevW, pow_succ', Module.End.mul_apply,
      map_smul, zero_smul, add_zero]

private lemma primitive (hr : 0 < r) (n : ℕ) : S.D (prim S n) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [prim, S.down_zero]
    | succ n =>
      rw [prim.eq_2, map_sub, map_sum]
      have h : ∀ j ∈ range (n+1),
          S.D (weights r (j+1) • (S.U^(j+1)) (prim S (n-j))) =
          (r:ℚ) • (weights r j • (S.U^j) (prim S (n-j))) +
          prevW r j • (S.U^j) (prim S (n-j)) := by
        intro j _
        rw [map_smul, lower S (ih (n-j) (by omega)) j, smul_smul, w_rec hr,
          add_smul, mul_smul]
      rw [sum_congr rfl h, sum_add_distrib, ← Finset.smul_sum, ← expand, prev_sum]
      abel

private lemma ortho {x y : W} (hx : S.D x = 0) {i j n : ℕ} (hij : i < j) (hjn : j ≤ n) :
    S.B n ((S.U^i) x) ((S.U^j) y) = 0 := by
  induction i generalizing j n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      cases j with
      | zero => omega
      | succ j =>
        rw [S.symm, pow_succ', Module.End.mul_apply, S.adj]
        simp [hx]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases j with
      | zero => omega
      | succ j =>
        rw [S.symm, pow_succ' S.U j, Module.End.mul_apply, S.adj, lower S hx i,
          map_smul, S.symm, ih (j:=j) (n:=n) (by omega) (by omega), smul_zero]

private lemma norm_power {x : W} (hx : S.D x = 0) {i n : ℕ} (hi : i ≤ n) :
    S.B n ((S.U^i) x) ((S.U^i) x) =
        (r:ℚ)^i * (i.factorial : ℚ) * S.B (n-i) x x := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have ha := S.adj n ((S.U^i) x) ((S.U^(i+1)) x)
      rw [← Module.End.mul_apply, ← pow_succ'] at ha
      rw [ha, lower S hx i, map_smul, smul_eq_mul, ih (n:=n) (by omega),
        Nat.succ_sub_succ_eq_sub, Nat.factorial_succ, pow_succ]
      push_cast
      ring

private lemma pair_terms (hr : 0 < r) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hne : i ≠ j) :
    S.B n (weights r i • (S.U^i) (prim S (n-i)))
        (weights r j • (S.U^j) (prim S (n-j))) = 0 := by
  rw [map_smul, map_smul, LinearMap.smul_apply]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ortho S (primitive S hr _) h hj, smul_zero, smul_zero]
  · rw [S.symm, ortho S (primitive S hr _) h hi, smul_zero, smul_zero]

/-- The rank series is a convolution with a nonnegative sequence starting at one. -/
theorem factorization (hr : 0 < r) (S : System r W) :
    ∃ q : ℕ → ℚ, q 0 = 1 ∧ (∀ n, 0 ≤ q n) ∧
      (fun n => S.B n (S.F n) (S.F n)) = conv (kern r) q := by
  refine ⟨fun n => S.B n (prim S n) (prim S n), ?_, fun n => S.pos n _, ?_⟩
  · simp [prim, S.base]
  funext n
  dsimp [conv]
  rw [expand S n, map_sum]
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [S.symm, map_sum, sum_eq_single_of_mem i hi]
  · rw [map_smul, map_smul, LinearMap.smul_apply,
      norm_power S (primitive S hr _) hin, smul_eq_mul, smul_eq_mul, kern]
    ring
  · intro j hj hne
    exact pair_terms S hr hin (Nat.le_of_lt_succ (mem_range.mp hj)) hne.symm

end Differential
