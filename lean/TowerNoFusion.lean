import TowerWordAction

/- Independent check of the no-fusion and individual-class assertions of §9.
Uses the split maps supplied by the proved branching theorem. -/
namespace Critical
open Gaetz Virtual Characters
open scoped Classical

private theorem conj_stable {A : Type} [Group A] (a g x : A) :
    IsConj a (g⁻¹*x*g) ↔ IsConj a x := by
  have hc : IsConj (g⁻¹*x*g) x := isConj_iff.mpr ⟨g,by group⟩
  exact ⟨fun h => h.trans hc,fun h => h.trans hc.symm⟩

theorem no_fusion_of_onto {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    (e : A →* B) (h : Function.Surjective (res e)) (x y : A) :
    IsConj (e x) (e y) ↔ IsConj x y := by
  constructor
  · intro hxy
    obtain ⟨g,hg⟩ := isConj_iff.mp hxy
    have he (χ : IrreducibleCharacter A) : χ.val x = χ.val y := by
      obtain ⟨z,hz⟩ := h (basis χ)
      have hz' := congrArg character hz
      rw [character_res,character_basis] at hz'
      rw [←hz',Function.comp_apply,Function.comp_apply,←hg]
      simpa only [inv_inv] using (character_class z g⁻¹ (e x)).symm
    let f : A → ℂ := fun a => if IsConj x a then 1 else 0
    have hf : IsClassFunction f := by
      intro g a
      simp only [f,conj_stable]
    have hsame : f x = f y := by
      rw [← reconstruct hf]
      unfold synth
      exact Finset.sum_congr rfl fun χ _ => by rw [he χ]
    by_contra hn
    unfold f at hsame
    rw [if_pos (IsConj.refl _),if_neg hn] at hsame
    exact one_ne_zero hsame
  · intro hxy
    obtain ⟨g,hg⟩ := isConj_iff.mp hxy
    exact isConj_iff.mpr ⟨e g, by rw [←hg,map_mul,map_mul,map_inv]⟩

namespace DualTower
variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}
    (T : DualTower i r)
include T

theorem no_fusion {m n : ℕ} (h : m ≤ n) (x y : G m) :
    IsConj (inclusion i h x) (inclusion i h y) ↔ IsConj x y := by
  apply no_fusion_of_onto
  rw [← T.lower_eq_res]
  exact T.system.lower_surjective h

theorem first_class_size {a : G 1} (ha : a ≠ 1) (n : ℕ) :
    Nat.card {x : G (n+1) // IsConj (firstMap i n a) x} =
      (n+1)*Nat.card {y : G 1 // IsConj a y} := by
  induction n with
  | zero => simp [firstMap]
  | succ n ih =>
    let p (x : G (n+2)) := IsConj (firstMap i (n+1) a) x
    have hv (x : G (n+2)) (hx : p x) : fixed (i (n+1)) x = r*(n+1) := by
      have hm := (moved_iff_from_first T.bottom T.injective (ringDual_iff.mp T.relation)
        T.positive (n+1) x).mpr ⟨a,ha,hx⟩
      have hl := fixed_le (i (n+1)) x
      unfold moved at hm
      rw [T.index, Nat.mul_succ] at hm hl
      omega
    have hc := count_fixed_pairs (i (n+1)) (T.injective _) p
      (fun g x => conj_stable _ g x) (r*(n+1)) hv
    have hf (x : G (n+1)) : p (i (n+1) x) ↔ IsConj (firstMap i n a) x :=
      no_fusion_of_onto _ (T.system.onto (n+1)) _ _
    rw [T.index, Nat.card_congr (Equiv.subtypeEquivRight hf),ih] at hc
    apply Nat.eq_of_mul_eq_mul_right (show 0 < r*(n+1) from Nat.mul_pos T.positive (Nat.succ_pos _))
    exact hc.trans (by ring)

end DualTower
end Critical
