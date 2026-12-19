import Negative
import Third
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Oscillation for all the higher differences in each example

If a sequence exceeds every constant multiple of a geometric progression
arbitrarily late, so does each of its iterated backward differences. The
same reasoning applied to its negative gives the opposite inequality.
-/
namespace Differential

def Exceeds (f : ℕ → ℚ) (q : ℚ) : Prop :=
  ∀ (B : ℚ) (N : ℕ), ∃ i, N ≤ i ∧ B*q^i < f i

variable {f : ℕ → ℚ} {q : ℚ}

private theorem exceeds_diff (hq : 1 < q) (h : Exceeds f q) :
    Exceeds (diff f) q := by
  intro B N
  by_contra hno
  have hup : ∀ i, N ≤ i → diff f i ≤ B*q^i := by
    intro i hi
    exact le_of_not_gt (fun hc => hno ⟨i, hi, hc⟩)
  let C := max (max 0 (f N)) (B*q/(q-1))
  have hpos : 0 < q := by linarith
  have hc : max 0 (f N) ≤ C := le_max_left _ _
  have hc0 : 0 ≤ C := le_trans (le_max_left _ _) hc
  have hcn : f N ≤ C := le_trans (le_max_right _ _) hc
  have hm : B*q ≤ C*(q-1) := (div_le_iff₀ (by linarith : 0 < q-1)).mp (le_max_right _ _)
  have hbound : ∀ i, N ≤ i → f i ≤ C*q^i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      exact le_trans hcn (le_mul_of_one_le_right hc0 (one_le_pow₀ hq.le))
    | succ i hi ih =>
      have hs := hup (i+1) (by omega)
      rw [diff_succ, pow_succ] at hs
      rw [pow_succ]
      linarith only [ih, hs, mul_le_mul_of_nonneg_right hm (show 0 ≤ q^i by positivity)]
  obtain ⟨i, hi, hn⟩ := h C N
  exact (not_lt_of_ge (hbound i hi)) hn

private theorem exceeds_iter (hq : 1 < q) (h : Exceeds f q) (k : ℕ) :
    Exceeds (iterDiff k f) q := by
  induction k with
  | zero => exact h
  | succ k ih =>
    unfold iterDiff
    rw [Function.iterate_succ_apply']
    exact exceeds_diff hq ih

private theorem exceeds_neg_iter (hq : 1 < q) {s k : ℕ}
    (h : Exceeds (fun n => -iterDiff s f n) q) (hk : s ≤ k) :
    Exceeds (fun n => -iterDiff k f n) q := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have heq : (fun n => -iterDiff (k+1) f n) = diff (fun n => -iterDiff k f n) := by
      unfold iterDiff
      rw [Function.iterate_succ_apply']
      funext n
      cases n with
      | zero => rfl
      | succ n => simp only [diff_succ]; ring
    rw [heq]
    exact exceeds_diff hq ih

private theorem from_progression {L s : ℕ} {R : ℚ}
    (hL : 1 ≤ L) (hq : 1 < q) (hR : q^L < R)
    (hf : ∀ j, R^j ≤ f (L*j+s)) : Exceeds f q := by
  intro B N
  have hpos : 0 < q := by linarith
  have ht : 1 < R / q^L := (one_lt_div (by positivity)).mpr hR
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B*q^s) ht
  let i := j+N
  have hh : B*q^s < (R/q^L)^i :=
    lt_of_lt_of_le hj (pow_le_pow_right₀ ht.le (Nat.le_add_right _ _))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hh
  refine ⟨L*i+s, ?_, lt_of_lt_of_le ?_ (hf i)⟩
  · have : i ≤ L*i := Nat.le_mul_of_pos_left i hL
    unfold i at *
    omega
  · rw [pow_add, pow_mul]
    linarith only [hh]

private theorem both_signs {L s : ℕ} {R : ℚ} (hL : 1 ≤ L)
    (hf : ∀ j, R^j ≤ f (L*j) ∧ iterDiff s f (L*j+L) ≤ -f (L*j))
    (hq : 1 < q) (hR : q^L < R) {k : ℕ} (hk : s ≤ k) (B : ℚ) (N : ℕ) :
    (∃ i, N ≤ i ∧ B*q^i < iterDiff k f i) ∧
    (∃ i, N ≤ i ∧ iterDiff k f i < -(B*q^i)) := by
  have hplus : Exceeds f q :=
    from_progression (s:=0) hL hq hR (fun j => (hf j).1)
  have hminus : Exceeds (fun n => -iterDiff s f n) q := by
    apply from_progression (s:=L) hL hq hR
    intro j
    dsimp only
    linarith only [(hf j).1, (hf j).2]
  refine ⟨exceeds_iter hq hplus k B N, ?_⟩
  obtain ⟨i, hi, hlt⟩ := exceeds_neg_iter hq hminus hk B N
  exact ⟨i, hi, by linarith⟩

/-- One parameter-1 system works simultaneously for every order at least 2. -/
theorem oscillation_1 :
    ∃ (p : ℕ → ℕ) (A : ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ),
      p 0 = 1 ∧
      (∀ n i j, A n i j = 0 ∨ A n i j = 1) ∧
      (∀ n i, ∃ j, A n i j = 1) ∧
      (∀ i j, (∑ w, A 0 w i * A 0 w j) = if i=j then (1:ℚ) else 0) ∧
      (∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
        (∑ v, A n i v * A n j v) + if i=j then (1:ℚ) else 0) ∧
      ∀ (q : ℚ), 1 < q → q^12 < 112 → ∀ (k : ℕ), 2 ≤ k → ∀ (B : ℚ) (N : ℕ),
        (∃ i, N ≤ i ∧ B*q^i < iterDiff k (fun n => (p n:ℚ)) i) ∧
        (∃ i, N ≤ i ∧ iterDiff k (fun n => (p n:ℚ)) i < -(B*q^i)) := by
  obtain ⟨p, A, hp, hb, he, h0, hS, h⟩ := negative_second_differences
  refine ⟨p, A, hp, hb, he, h0, hS, ?_⟩
  intro q hq hR k hk B N
  apply both_signs (L:=12) (s:=2) (R:=112) (by decide) _ hq hR hk B N
  intro j
  exact ⟨by exact_mod_cast (h j).1, (h j).2.le⟩

/-- One parameter-2 system works simultaneously for every order at least 3. -/
theorem oscillation_2 :
    ∃ (p : ℕ → ℕ) (A : ∀ n : ℕ, Fin (p (n+1)) → Fin (p n) → ℚ),
      p 0 = 1 ∧
      (∀ n i j, A n i j = 0 ∨ A n i j = 1) ∧
      (∀ n i, ∃ j, A n i j = 1) ∧
      (∀ i j, (∑ w, A 0 w i * A 0 w j) = if i=j then (2:ℚ) else 0) ∧
      (∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
        (∑ v, A n i v * A n j v) + if i=j then (2:ℚ) else 0) ∧
      ∀ (q : ℚ), 1 < q → q^7 < 201 → ∀ (k : ℕ), 3 ≤ k → ∀ (B : ℚ) (N : ℕ),
        (∃ i, N ≤ i ∧ B*q^i < iterDiff k (fun n => (p n:ℚ)) i) ∧
        (∃ i, N ≤ i ∧ iterDiff k (fun n => (p n:ℚ)) i < -(B*q^i)) := by
  obtain ⟨p, A, hp, hb, he, h0, hS, h⟩ := negative_third_differences
  refine ⟨p, A, hp, hb, he, h0, hS, ?_⟩
  intro q hq hR k hk B N
  apply both_signs (L:=7) (s:=3) (R:=201) (by decide) _ hq hR hk B N
  intro j
  exact ⟨by exact_mod_cast (h j).1, (h j).2⟩

end Differential
