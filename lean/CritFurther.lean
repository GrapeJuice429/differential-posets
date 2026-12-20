import CritMain
import TowerWordAction

namespace Critical
open Polynomial Virtual Examples Reading
open scoped Classical

/-- A path legal from some other rank but dropping below rank zero from m
acts by zero there under its word polynomial. -/
theorem DualTower.below_bottom {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r n m : ℕ} (T : DualTower i r)
    (p : Walk n n) (hm : m < p.depth) :
    aeval (T.system.W m) (p.poly r) = 0 := by
  rw [p.expansion T.positive, _root_.map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j < p.depth
  · have hz : p.coefficients r j = 0 := Nat.eq_zero_of_not_pos fun h =>
      hj.not_ge ((p.support T.positive j).mp h).1
    rw [hz,Nat.cast_zero,_root_.map_zero,zero_mul,_root_.map_zero]
  rw [_root_.map_mul,T.falling_past_bottom (show m < j by omega),mul_zero]

/-- The last point of §2 in the paper's indexing. -/
theorem System.gap_distance {M : ℕ → Type} [∀ n, AddCommGroup (M n)]
    [∀ n, Module.Free ℤ (M n)] [∀ n, Module.Finite ℤ (M n)] {r m j : ℕ}
    (S : System M r) (h₀ : ranks M 0 = 1) (hj : 1 ≤ j) (hm : j ≤ m) (hr : 1 < r*j) :
    gap (ranks M) (m-j) ≤ gap (ranks M) m :=
  S.gap_bound h₀ (by omega) (by rwa [Nat.sub_sub_self hm])

theorem Local.lifted_chain {R : Type} [CommRing R] {b : ℕ} (g : ℕ) (P : Fin b → R[X])
    (h : ∀ i j, i ≤ j → P j ∣ P i) :
    ∀ i j, i ≤ j → Local.lifted g P j ∣ Local.lifted g P i := by
  intro i j hij
  have hd := Local.pad_chain (g-b) h i j hij
  simp only [Local.lifted, Local.extra, mem_prefixSet]
  by_cases hgj : j.val < g
  · rw [if_pos hgj,if_pos (lt_of_le_of_lt (show i.val ≤ j.val from hij) hgj)]
    exact mul_dvd_mul_right hd _
  rw [if_neg hgj]
  split
  · exact dvd_mul_of_dvd_left hd _
  · exact hd

end Critical
