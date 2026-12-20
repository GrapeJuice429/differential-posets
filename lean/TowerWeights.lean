import TowerSplit
import CritPolynomials
import CritUnique

/-!
# Integer specialization for arbitrary positive Young weights

Divide all weights by their common content, then substitute its square
times X in the test polynomial. This gives an integral isomorphism of
cokernels for every specialization, including singular ones.
-/

noncomputable section
namespace Critical.Young
open Polynomial
open scoped Classical Matrix
variable {c n : ℕ} (d : Fin c → ℕ)

/-- Weighted up after down, without a primitivity hypothesis. -/
def W : ∀ n, Module.End ℤ (Level c n)
  | 0 => 0
  | n+1 => (up d n).comp (down d n)

theorem system_W (h : content d = 1) (n : ℕ) : (system d h).W n = W d n := by
  cases n <;> rfl

theorem content_dvd (j : Fin c) : content d ∣ d j := Finset.gcd_dvd (Finset.mem_univ j)

theorem content_pos (hc : 0 < c) (hd : ∀ j, 0 < d j) : 0 < content d :=
  Nat.pos_of_dvd_of_pos (content_dvd d ⟨0,hc⟩) (hd _)

def reduced (j : Fin c) := d j / content d

theorem scale : (fun j => content d * reduced d j) = d := by
  funext j
  exact Nat.mul_div_cancel' (content_dvd _ _)

theorem content_reduced (h : 0 < content d) : content (reduced d) = 1 := by
  have he := congrArg content (scale d)
  rw [content,Finset.gcd_mul_left,normalize_eq] at he
  exact Nat.eq_of_mul_eq_mul_left h (he.trans (mul_one _).symm)

theorem parameter_reduced : parameter d = content d ^ 2 * parameter (reduced d) := by
  have he := congrArg parameter (scale d)
  simp only [parameter,mul_pow,← Finset.mul_sum] at he
  exact he.symm

theorem weight_reduced (X Y : Shape c) :
    weight d X Y = content d * weight (reduced d) X Y := by
  unfold weight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact_mod_cast (congrFun (scale d) j).symm
  · rw [mul_zero]

theorem matrix_reduced (n : ℕ) : matrix d n = (content d : ℤ) • matrix (reduced d) n := by
  ext A B
  exact weight_reduced _ _ _

theorem up_reduced (n : ℕ) : up d n = (content d : ℤ) • up (reduced d) n := by
  apply LinearMap.ext
  intro x
  rw [up,matrix_reduced,Matrix.mulVecLin_apply,Matrix.smul_mulVec]
  rfl

theorem down_reduced (n : ℕ) : down d n = (content d : ℤ) • down (reduced d) n := by
  apply LinearMap.ext
  intro x
  rw [down,matrix_reduced,Matrix.transpose_smul,Matrix.mulVecLin_apply,Matrix.smul_mulVec]
  rfl

theorem W_reduced (n : ℕ) : W d n = (content d : ℤ)^2 • W (reduced d) n := by
  cases n with
  | zero => rw [W,W,smul_zero]
  | succ n =>
    apply LinearMap.ext
    intro x
    rw [W,up_reduced,down_reduced,W,LinearMap.comp_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,LinearMap.smul_apply,LinearMap.comp_apply,
      ← mul_smul,pow_two]

theorem W_aeval (h : 0 < content d) (n : ℕ) (Q : ℤ[X]) :
    aeval (W d n) Q = aeval ((system (reduced d) (content_reduced d h)).W n)
      (Q.comp (C ((content d : ℤ)^2) * X)) := by
  rw [aeval_comp,_root_.map_mul,aeval_C,aeval_X,← Algebra.smul_def,system_W,← W_reduced]

theorem weighted_blocks (h : 0 < content d) (n : ℕ) (Q : ℤ[X]) :
    Nonempty (Coker (aeval (W d n) Q) ≃ₗ[ℤ] (∀ i : Fin (maxGap (ranks c) n),
      Block (levelPoly (ranks c) (parameter d / content d ^ 2) n i.val)
        (Q.comp (C ((content d : ℤ)^2) * X)))) := by
  have hp : parameter d / content d ^ 2 = parameter (reduced d) := by
    rw [parameter_reduced,Nat.mul_div_cancel_left _ (pow_pos h 2)]
  rw [W_aeval d h,hp,← level_ranks]
  apply System.blocks
  rw [level_ranks,ranks_zero]

variable {d} {e : Fin c → ℕ}

theorem weighted_cokernel (hc : 0 < c) (hd : ∀ j, 0 < d j)
    (hp : parameter d = parameter e) (hb : content d = content e) (n : ℕ) (Q : ℤ[X]) :
    Nonempty (Coker (aeval (W d n) Q) ≃ₗ[ℤ] Coker (aeval (W e n) Q)) := by
  have h := content_pos d hc hd
  have he := weighted_blocks d h n Q
  rw [hp,hb] at he
  exact ⟨he.some.trans (weighted_blocks e (hb ▸ h) n Q).some.symm⟩

/-- Equal order parameter and content give identical integer Smith entries. -/
theorem weighted_smith (hc : 0 < c) (hd : ∀ j, 0 < d j)
    (hp : parameter d = parameter e) (hb : content d = content e) (n : ℕ) (Q : ℤ[X])
    {b : ℕ} {s t : Fin b → ℕ} (hs : Smith (aeval (W d n) Q) s)
    (ht : Smith (aeval (W e n) Q) t) : s = t :=
  hs.unique ht (weighted_cokernel hc hd hp hb n Q)

end Critical.Young
