import TowerDepth
import TowerSpectrum
import TowerTranspose
import CritBounds

/-!
# Normal ordering as a sum of tensor multipliers

Here the embedding over many ranks is the actual composite group map.
A falling word acting past rank zero is zero, and every other falling
word is the multiplier of a single induced trivial character.
-/
noncomputable section
namespace Critical
open Polynomial Virtual Gaetz
open scoped Classical Matrix

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {m n r k : ℕ}

def inclusion (i : ∀ n, G n →* G (n+1)) (h : m ≤ n) : G m →* G n :=
  Nat.leRecOn (C := fun b => G m →* G b) h
    (fun {b} f => (i b).comp f) (MonoidHom.id _)

omit [∀ n, Fintype (G n)] in
@[simp] lemma inclusion_self (n : ℕ) : inclusion i (le_refl n) = MonoidHom.id _ :=
  Nat.leRecOn_self _

omit [∀ n, Fintype (G n)] in
lemma inclusion_succ (h : m ≤ n) :
    inclusion i (Nat.le_succ_of_le h) = (i n).comp (inclusion i h) :=
  Nat.leRecOn_succ h _

namespace DualTower
variable (T : DualTower i r)

include T in
theorem inclusion_injective (h : m ≤ n) : Function.Injective (inclusion i h) := by
  induction n,h using Nat.le_induction with
  | base => rw [inclusion_self]; exact Function.injective_id
  | succ n h ih =>
    rw [inclusion_succ h]
    exact (T.injective n).comp ih

theorem lower_eq_res (h : m ≤ n) : T.system.lower h = res (inclusion i h) := by
  induction n,h using Nat.le_induction with
  | base =>
    rw [System.lower_self,inclusion_self]
    apply LinearMap.ext
    intro x
    apply character_injective
    rw [character_res]
    rfl
  | succ n h ih =>
    rw [System.lower_succ _ h,inclusion_succ h,ih]
    apply LinearMap.ext
    intro x
    apply character_injective
    change character (res _ (res _ _)) = character (res _ _)
    rw [character_res,character_res,character_res]
    rfl

theorem raise_eq_ind (h : m ≤ n) : T.system.raise h = ind (inclusion i h) := by
  have he := T.lower_transpose h
  rw [T.lower_eq_res,res] at he
  have eq : (multiplicity (inclusion i h))ᵀ = (LinearMap.toMatrix' (T.system.raise h))ᵀ := by
    apply Matrix.toLin'.injective
    exact he
  have he' := Matrix.transpose_injective eq
  rw [ind,he']
  exact (Matrix.toLin'_toMatrix' _).symm

theorem falling_tensor (h : k ≤ n) :
    aeval (T.system.W n) (falling r k) =
      mulBy (ind (inclusion i (Nat.sub_le n k)) (unit (G (n-k)))) := by
  have he := T.system.raise_lower (Nat.sub_le n k)
  rw [Nat.sub_sub_self h,T.raise_eq_ind,T.lower_eq_res] at he
  rw [← he]
  exact LinearMap.ext (coset_tensor _)

theorem falling_past_bottom (h : n < k) :
    aeval (T.system.W n) (falling r k) = 0 := by
  obtain ⟨q,hq⟩ := dvd_trans (levelPoly_dvd_falling
    (ranks (fun j => Virtual (G j))) r n 0) (falling_dvd r h)
  rw [hq,_root_.map_mul,T.system.annihilator T.rank_zero,zero_mul]

theorem normal_action (p : Walk n n) :
    p.run T.system = ∑ k ∈ Finset.range (p.downs+1), (p.coefficients r k : ℤ) •
      (if k ≤ n then mulBy (ind (inclusion i (Nat.sub_le n k)) (unit (G (n-k)))) else 0) := by
  rw [Walk.run_eq_aeval, p.expansion T.positive, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [_root_.map_mul,aeval_C,← Algebra.smul_def]
  split
  · next h => rw [T.falling_tensor h]
  · next h => rw [T.falling_past_bottom (Nat.lt_of_not_ge h)]

theorem top_multiplicity (w : WordSum n) :
    rootMultiplicity (dimension (T.V w)) (mulBy (T.V w)).charpoly = 1 := by
  rw [T.V_action,T.V_dimension]
  exact T.system.word_top_simple T.rank_zero T.positive w

end DualTower
end Critical
