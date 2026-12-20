import TowerSegments
import TowerSymmetric

/-!
# Descent from arbitrarily high ranks for every parameter

For parameter one, the natural symmetric subgroup lemma supplies the
point fixed in the preceding rank. For larger parameters it is supplied
by the coordinate deficit computation.
-/

namespace Critical.Descent
open Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
  {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem from_cofinal_characters (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 0 < r)
    (high : 2 ≤ r → ∃ L : ℕ, ∀ n : ℕ, L ≤ n+1 →
      ∃ e : G (n+1) ≃* Wreath (G 1) (n+1), models i e) :
    Fintype.card (G 1) = r ∧ ∃ e : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, e (n+1) (i n x) = stdIncl (G 1) n (e n x) := by
  refine ⟨size_first h0 hi ht,glue_from_actions h0 hi ht ?_ ?_⟩
  · intro n e he
    by_cases hr' : 2 ≤ r
    · exact fixed_pivot_many h0 hi ht hr' he
    have er : r = 1 := by omega
    subst r
    haveI : Subsingleton (G 1) := Fintype.card_le_one_iff_subsingleton.mp (size_first h0 hi ht).le
    obtain ⟨j,hj⟩ := fixed_pivot_one h0 hi ht n e he
    exact ⟨j,fun x => ⟨hj x,Subsingleton.elim _ _⟩⟩
  · intro m
    by_cases hr' : 2 ≤ r
    · obtain ⟨L,hL⟩ := high hr'
      exact ⟨L+m,by omega,hL _ (by omega)⟩
    have er : r = 1 := by omega
    subst r
    exact ⟨m,by omega,rank_one_fixed_wreath h0 hi ht m⟩

end Critical.Descent
