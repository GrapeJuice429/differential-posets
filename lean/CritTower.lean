import CritInduced
import TowerTranspose
import TowerBoundary

/-!
# Unit counts and the induced representation on infinite dual towers

These statements concern the representation critical group itself and
the Smith entries of its full integer Laplacian in the representation
ring. The only assumptions on a tower are those in `DualTower`.
-/

noncomputable section
namespace Critical
open Gaetz Virtual Polynomial
open scoped Classical

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
  {i : ∀ n, G n →* G (n+1)} {r n k ℓ b : ℕ} {s : Fin b → ℕ}

/-- The balanced word for the permutation representation induced from rank `n-k`. -/
def fallingSum (hk : 0 < k) (hn : k ≤ n) : WordSum n :=
  WordSum.single (Walk.fallingWord (Nat.sub_le n k))
    (by rwa [Walk.fallingWord_downs,Nat.sub_sub_self hn])

theorem fallingSum_poly (hk : 0 < k) (hn : k ≤ n) (r : ℕ) :
    (fallingSum hk hn).poly r = falling r k := by
  rw [fallingSum,WordSum.single_poly,Walk.fallingWord_poly,Nat.sub_sub_self hn]

namespace DualTower
variable (T : DualTower i r) (w : WordSum n)

include T in
theorem young_gaps (h : r = 1) : YoungGaps (ranks (fun n => Virtual (G n))) := by
  letI : Finite (ConjClasses (G 1)) := Finite.of_surjective _ ConjClasses.mk_surjective
  have hc : 0 < Nat.card (ConjClasses (G 1)) := Nat.card_pos
  have hl := Nat.card_le_card_of_surjective (ConjClasses.mk : G 1 → _) ConjClasses.mk_surjective
  rw [show Nat.card (G 1) = Fintype.card (G 1) from Nat.card_eq_fintype_card,T.classification.1,h] at hl
  rw [T.ranks_eq]
  exact ⟨by rw [Young.gap_one]; omega, fun _ _ hi hij => Young.gaps_mono_positive hc hi hij⟩

theorem modular_dimension [Fact ℓ.Prime] :
    modDim (K (T.V w)) ℓ = residueSum (Young.ranks (Nat.card (ConjClasses (G 1)))) r n
      (centered r n (w.poly r)) ℓ - 1 := by
  rw [modDim_equiv (T.critical_is_torsion w).some ℓ,T.laplacian_eq,← T.ranks_eq]
  exact T.system.critical_mod_dimension T.rank_zero (w.strict_top T.positive)

theorem unit_count (hs : Smith (laplacian (T.V w)) s) :
    unitCount s = Young.ranks (Nat.card (ConjClasses (G 1))) n -
      sSup {a : ℕ | ∃ p : ℕ, ∃ _ : Fact p.Prime,
        residueSum (Young.ranks (Nat.card (ConjClasses (G 1)))) r n
          (centered r n (w.poly r)) p = a} := by
  rw [T.laplacian_eq] at hs
  rw [← T.ranks_eq]
  exact T.system.critical_units T.rank_zero hs

theorem single_units (hr : 1 < r) (p : Walk n n) (hp : 0 < p.downs)
    (hs : Smith (laplacian (T.V (WordSum.single p hp))) s) :
    unitCount s = below (Young.ranks (Nat.card (ConjClasses (G 1)))) n p.downs := by
  rw [T.laplacian_eq,WordSum.single_poly] at hs
  rw [← T.ranks_eq]
  exact T.system.word_units T.rank_zero hr p hp hs

theorem interior_units (p : Walk n n) (hp : 0 < p.downs) (hn : p.downs < n)
    (hs : Smith (laplacian (T.V (WordSum.single p hp))) s) :
    Young.ranks (Nat.card (ConjClasses (G 1))) (n-p.downs) ≤ unitCount s := by
  rw [T.laplacian_eq,WordSum.single_poly] at hs
  rw [← T.ranks_eq]
  apply T.system.interior_units T.rank_zero T.positive _ p hp hn hs
  rw [T.ranks_eq]
  letI : Finite (ConjClasses (G 1)) := Finite.of_surjective _ ConjClasses.mk_surjective
  exact fun _ _ hi hij => Young.gaps_mono_positive Nat.card_pos hi hij

theorem boundary (T : DualTower i 1) (hn : 2 ≤ n) (p : Walk n n) (hp : 0 < p.downs)
    (hk : p.downs = n) (hs : Smith (laplacian (T.V (WordSum.single p hp))) s) :
    ∃ c : ℕ → ℕ, c n = 1 ∧
      p.poly 1 = ∑ j ∈ Finset.range (n+1), C (c j : ℤ) * falling 1 j ∧
      ∃ hb : 0 < b, s ⟨0,hb⟩ = boundaryGcd n c ∧ (unitCount s = 0 ↔ 1 < boundaryGcd n c) := by
  rw [T.laplacian_eq,WordSum.single_poly] at hs
  obtain ⟨c,hc,he,hf,hu⟩ := T.system.boundary_word T.rank_zero (T.young_gaps rfl).one hn p hk hs
  exact ⟨c,hc,he,_,hf,hu⟩

theorem induced_trivial (hk : 0 < k) (hn : k ≤ n) :
    T.V (fallingSum hk hn) = T.system.upPower n k (unit (G (n-k))) := by
  have he := T.system.raise_lower (Nat.sub_le n k)
  rw [Nat.sub_sub_self hn] at he
  rw [V,WordSum.run_eq_aeval,fallingSum_poly,← he,LinearMap.comp_apply]
  exact congrArg (T.system.upPower n k) (T.downPower_unit n k)

theorem lower_transpose_matrix (n k : ℕ) : T.system.lowerMatrix n k =
    productMap (LinearMap.toMatrix' (T.system.upPower n k)).transpose.mulVecLin
      (T.system.upPower n k) (inducedIndex r n k) := by
  rw [System.lowerMatrix,T.downPower_transpose]

theorem induced_laplacian (hk : 0 < k) (hn : k ≤ n) :
    laplacian (T.V (fallingSum hk hn)) = T.system.upper n k := by
  rw [T.laplacian_eq,fallingSum_poly,T.system.upper_eq hn]

theorem induced_dimension (hk : 0 < k) (hn : k ≤ n) :
    dimension (T.V (fallingSum hk hn)) = (inducedIndex r n k : ℤ) := by
  rw [T.V_dimension,fallingSum_poly,falling_top _ hn]

theorem induced_permutation (hk : 0 < k) (hn : k ≤ n) (hd : 1 < inducedIndex r n k)
    (ht : Smith (T.system.lowerMatrix n k) s) :
    b = Young.ranks (Nat.card (ConjClasses (G 1))) (n-k) ∧ OneFree s ∧
      unitCount s = below (Young.ranks (Nat.card (ConjClasses (G 1)))) n (2*k) - epsilon r n k ∧
      2*b ≤ Young.ranks (Nat.card (ConjClasses (G 1))) n + unitCount s ∧
      Nonempty (K (T.V (fallingSum hk hn)) ≃ₗ[ℤ]
        inducedGroup (Young.ranks (Nat.card (ConjClasses (G 1))) n) (inducedIndex r n k) s) := by
  rw [← T.ranks_eq]
  have hb : ranks (fun n => Virtual (G n)) (n-k) = b := ht.diagonal.rank
  subst b
  obtain ⟨hz,hu,hle,he⟩ := T.system.induced_permutation T.rank_zero T.positive
    T.young_gaps hk hn hd ht
  have hK := T.critical_is_torsion (fallingSum hk hn)
  rw [← T.induced_laplacian hk hn] at he
  exact ⟨rfl,hz,hu,hle,⟨hK.some.trans he.some⟩⟩

end DualTower

namespace Standard

variable (H : Type) [Group H] [Fintype H] (w : WordSum n)

theorem modular_dimension [Fact ℓ.Prime] :
    modDim (K (V H w)) ℓ = residueSum (Young.ranks (Nat.card (ConjClasses H))) (Fintype.card H)
      n (centered (Fintype.card H) n (w.poly (Fintype.card H))) ℓ - 1 := by
  rw [← colors H]
  exact (tower H).modular_dimension w

theorem unit_count (hs : Smith (laplacian (V H w)) s) :
    unitCount s = Young.ranks (Nat.card (ConjClasses H)) n -
      sSup {a : ℕ | ∃ p : ℕ, ∃ _ : Fact p.Prime,
        residueSum (Young.ranks (Nat.card (ConjClasses H))) (Fintype.card H) n
          (centered (Fintype.card H) n (w.poly (Fintype.card H))) p = a} := by
  rw [← colors H]
  exact (tower H).unit_count w hs

theorem induced_permutation (hk : 0 < k) (hn : k ≤ n) (hd : 1 < inducedIndex (Fintype.card H) n k)
    (ht : Smith ((tower H).system.lowerMatrix n k) s) :
    b = Young.ranks (Nat.card (ConjClasses H)) (n-k) ∧ OneFree s ∧
      unitCount s = below (Young.ranks (Nat.card (ConjClasses H))) n (2*k) -
        epsilon (Fintype.card H) n k ∧
      2*b ≤ Young.ranks (Nat.card (ConjClasses H)) n + unitCount s ∧
      Nonempty (K (V H (fallingSum hk hn)) ≃ₗ[ℤ]
        inducedGroup (Young.ranks (Nat.card (ConjClasses H)) n) (inducedIndex (Fintype.card H) n k) s) := by
  rw [← colors H]
  exact (tower H).induced_permutation hk hn hd ht

end Standard
end Critical
