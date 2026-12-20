import DesignRooted
import DesignInterpolateRim
import DesignResidueSeed
import DesignInterpolate

/-!
# Clique decomposition with a growing number of prescribed holes

Fix a graph R. When its order is a multiple of d(d−1) and it meets
the degree and edge-count tests for a d-clique decomposition, every
sufficiently large number of disjoint copies of R can be deleted
from a complete graph with one spare vertex. The remainder admits
a d-clique decomposition. The graph R itself need not have one.
-/
namespace TorsionRealization.Design
open Function Finset
open scoped Classical
noncomputable section

namespace Residue
variable {d n : ℕ} {I : Type} [Fintype I] {R : I → I → Prop}

lemma none_admissible : Admissible d (empty (I := I) (J := I)) := by
  have z (i : I) : hits (fun _ : I => empty i i) = 0 := hits.eq_zero.mpr (fun _ t => t)
  refine ⟨fun _ _ a => a.elim,fun _ _ a => a.elim,?_,?_⟩
  · intro i
    exact (z i).symm ▸ dvd_zero (d-1)
  · have e (i : I) : hits (fun j : I => empty i j) = 0 := z i
    simp_rw [e,sum_const_zero]
    exact dvd_zero _

lemma complete_of_none (h : FullCovered d n (empty (I := I) (J := I))) :
    Has d (fun x y : Fin (n+1) => x ≠ y) := by
  obtain ⟨V,_,_,_,e,hv,_,h⟩ := h
  let f := Fintype.equivFinOfCardEq hv
  exact h.transfer f (by intro x y; simp [along,copies,empty,f.injective.eq_iff])

/-- A pair of consecutive group counts for groups of size d−1.
Use an empty switch and restore the d−1 new vertices together
with the spare vertex as a single block. -/
theorem pair (hd : 3 ≤ d) :
    ∃ k : ℕ, 0 < k ∧ GDD.Uniform d k (d-1) ∧ GDD.Uniform d (k+1) (d-1) := by
  let B := Fin (d-1)
  let F (x y : B) := x ≠ y
  have hb : Fintype.card B = d-1 := Fintype.card_fin _
  have one : Has d (cap Unit F) := by
    have h : (univ : Finset (Unit ⊕ B)).card = d := by
      rw [card_univ,Fintype.card_sum,Fintype.card_unit,hb]
      omega
    apply (Has.single _ h).mono_eq
    rintro (x|x) (y|y) <;> simp [F,cap.eq_1,cap.eq_2,cap.eq_3]
  have s : Switch d (empty (I := B)) empty (empty (I := Unit)) := by
    have h : Has d (blend (empty (I := B)) empty (empty (I := Unit))) := by
      refine ⟨∅,⟨by simp,by simp⟩,?_⟩
      rintro (x|x) (y|y) <;> simp [shadow,empty,blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4]
    exact ⟨h,h⟩
  obtain ⟨a,ha,k⟩ := Residue.append hd (dvd_of_eq hb.symm)
    (none_admissible (I := Unit)) s one (H := F) (by simp [empty]) (by simp [empty])
  obtain ⟨b,hb',l⟩ := full_progression (R := empty (I := Unit)) hd
    (fun _ _ e => e.elim) (fun _ _ e => e.elim) none_admissible.deg
  let v := (d-1)*(a*b)
  have hv : 0 < v := Nat.mul_pos (by omega) (Nat.mul_pos ha hb')
  obtain ⟨J,_,hj,h⟩ := k v hv (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  refine adjacent_of_complete hd hv (dvd_mul_right _ _)
    (complete_of_none (l v hv (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))) ?_
  let V := Unit ⊕ (B ⊕ J × Unit)
  have hv' : Fintype.card V = v+d := by
    rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_sum,hj,hb]
    omega
  have g : Has d (fun x y : V => x ≠ y) := by
    unfold V
    apply h.mono_eq
    rintro (x|x|x) (y|y|y) <;>
      simp [allPairs,F,remaining,copies,empty,cap.eq_1,cap.eq_2,cap.eq_3,
        blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4]
  let f := Fintype.equivFinOfCardEq hv'
  exact g.transfer f (fun _ _ => f.injective.ne_iff.symm)

theorem seeds (hd : 3 ≤ d) (hp : 0 < Fintype.card I) (hw : d*(d-1) ∣ Fintype.card I)
    (hr : Admissible d R) (M z : ℕ) (hm : 0 < M) (hz : Fintype.card I ∣ z) :
    ∃ b : ℕ, 0 < b ∧ b ≡ z [MOD M] ∧ FullCovered d b R := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp hp
  obtain ⟨K,_,X,F,hk,hx,one,desc,sep⟩ := rim hd hp hw hr M z hm hz
  obtain ⟨U,_,_,P,Y,s⟩ := rooted hd hx
  have hb : d-1 ∣ Fintype.card (K × I) := by
    rw [Fintype.card_prod]
    exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans hw) _
  obtain ⟨L,hL,win⟩ := Residue.append hd hb hr s one (H := remaining (copies K R)) desc sep
  obtain ⟨J,_,hj,h⟩ := win (M*L) (Nat.mul_pos hm hL) (dvd_mul_left _ _)
  refine ⟨_,?_,?_,assemble h⟩
  · rw [hj]
    exact Nat.add_pos_right _ (Nat.mul_pos hm hL)
  rw [hj,Nat.add_comm]
  exact Nat.ModEq.self_mul_add.trans hk
end Residue

open Residue

theorem all_large_copies {I : Type} [Fintype I] {d : ℕ} {R : I → I → Prop}
    (hd : 3 ≤ d) (hp : 0 < Fintype.card I) (hw : d*(d-1) ∣ Fintype.card I)
    (hr : Admissible d R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Fintype.card I ∣ n → FullCovered d n R := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp hp
  exact interpolate hd hp ((dvd_mul_left _ _).trans hw)
    (full_progression hd hr.sep hr.sym hr.deg) (seeds hd hp hw hr) (pair hd)

end
end TorsionRealization.Design
