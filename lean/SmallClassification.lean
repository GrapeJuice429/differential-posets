import SmallMinimal
import SmallBinaryPairing
import TorsionTransfer

/-!
# Classification below twelve for ordinary differential posets

The statements here use the integral up-map cokernel and its Gram
cokernel, with the induced pairing and distinguished subgroup. They
also give the necessary parameter conditions for binary torsion.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function Differential

namespace Prefix
open Small

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] [DecidableEq P] [DecidableEq V]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} {r : ℕ} (h : Prefix r D C)

include h

/-- Any nonzero binary kernel vector gives the same weight when the group has order two. -/
theorem binary_labels_unique (e : Cok Cᵀ ≃+ ZMod 2) {a : V → ZMod 2}
    (ha : (ofPrefix h).Solution a) (hn : a ≠ 0) : labels e = a := by
  let f := Presentation.lift C ((solution_iff h _).mp ha)
  have hf (i : V) : f (cls C i) = a i := Presentation.lift_cls C _ _
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hi' : e (cls C i) ≠ 0 := by
    intro ht
    have hz := (map_eq_zero_iff e e.injective).mp ht
    exact hi (by rw [← hf, hz, map_zero]; rfl)
  funext j
  by_cases hj : e (cls C j) = 0
  · have hz := (map_eq_zero_iff e e.injective).mp hj
    rw [labels, ← hf, hz, map_zero, map_zero]
  · have he := e.injective ((h1 _ hj).trans (h1 _ hi').symm)
    rw [labels, ← hf, he, hf, h1 _ hi', h1 _ hi]

theorem binary_weight_kernel (e : Cok Cᵀ ≃+ ZMod 2) {a : V → ZMod 2}
    (ha : a ∈ modKernel 2 C) (hn : a ≠ 0) :
    binaryWeight e = (active a).card := by
  rw [binaryWeight, h.binary_labels_unique e ((solution_kernel_iff h 2 _).mpr ha) hn]

theorem binary_minimal {x : TorCok C} (hx : x ≠ 0) (hx2 : (2 : ℕ) • x = 0) :
    8 ≤ r ∧ Even r := by
  have hn : ¬Subsingleton (TorCok C) := fun _ => hx (Subsingleton.elim _ _)
  refine ⟨h.minimal hn, ?_⟩
  by_contra ho
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp ho
  have hr := h.annihilate x
  rw [hk, add_smul, mul_nsmul, hx2, smul_zero, one_smul, zero_add] at hr
  exact hx hr

theorem cyclic_minimal (ht : Nonempty (TorCok C ≃+ ZMod 2))
    (hg : Nonempty (TorCok (C * Cᵀ) ≃+ ZMod 4)) : 0 < r ∧ 8 ∣ r := by
  obtain ⟨e⟩ := ht
  exact ⟨h.pos, h.binary_cyclic_parameter ((torCokTranspose C h.injective).symm.trans e) hg⟩

omit h in
theorem eight_pairing (h : Prefix 8 D C) (e : Cok Cᵀ ≃+ ZMod 2) :
    (binaryWeight e = 24 ∧
      Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 0))) ∨
    (binaryWeight e = 21 ∧
      Nonempty (Isometry (gramMarked C h.injective) (squareCyclic 2 (by decide)))) := by
  have hw : binaryWeight e = 21 ∨ binaryWeight e = 24 :=
    (h.labeled e).eight_weight (label_nonzero e)
  rcases hw with h21 | h24
  · exact Or.inr ⟨h21, h.binary_cyclic e (by rw [h21]; decide)⟩
  · exact Or.inl ⟨h24, h.binary_hyperbolic e (by rw [h24]; decide)⟩

omit h in
theorem ten_pairing (h : Prefix 10 D C) (e : Cok Cᵀ ≃+ ZMod 2) :
    Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 0)) :=
  h.binary_hyperbolic e (h.labeled e).ten_weight

theorem below_twelve (hr : r < 12) :
    (Subsingleton (TorCok C) ∧ Subsingleton (TorCok (C * Cᵀ))) ∨
    ((r = 8 ∨ r = 10) ∧ Nonempty (TorCok C ≃+ ZMod 2) ∧
      (Nonempty (Isometry (gramMarked C h.injective) (RankOne.plane 2 (by decide) 0)) ∨
      (r = 8 ∧ Nonempty (Isometry (gramMarked C h.injective) (squareCyclic 2 (by decide)))))) := by
  by_cases ht : Subsingleton (TorCok C)
  · exact Or.inl ⟨ht, h.gram_subsingleton ht⟩
  have hp := h.below_twelve_parameters hr ht
  obtain ⟨e⟩ := h.below_twelve_binary hr ht
  let u := (torCokTranspose C h.injective).symm.trans e
  refine Or.inr ⟨hp, ⟨e⟩, ?_⟩
  rcases hp with rfl | rfl
  · exact (h.eight_pairing u).imp And.right (fun hh => ⟨rfl, hh.2⟩)
  · exact Or.inl (h.ten_pairing u)

end Prefix

variable {r : ℕ} {p : ℕ → ℕ} {X : Type*} [PartialOrder X] (o : Ordinary r p X)

theorem ordinary_classification_below_twelve (hr : r < 12) :
    (Subsingleton (TorCok (upZ o 2)) ∧ Subsingleton (TorCok (upZ o 2 * (upZ o 2)ᵀ))) ∨
    ((r = 8 ∨ r = 10) ∧ Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      (Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 2 (by decide) 0)) ∨
      (r = 8 ∧ Nonempty (Isometry (ordinaryMarked o) (squareCyclic 2 (by decide)))))) :=
  (ordinary_prefix o).below_twelve hr

theorem ordinary_binary_minimal {x : TorCok (upZ o 2)} (hx : x ≠ 0)
    (hx2 : (2 : ℕ) • x = 0) : 8 ≤ r ∧ Even r :=
  (ordinary_prefix o).binary_minimal hx hx2

theorem ordinary_cyclic_minimal (ht : Nonempty (TorCok (upZ o 2) ≃+ ZMod 2))
    (hg : Nonempty (TorCok (upZ o 2 * (upZ o 2)ᵀ) ≃+ ZMod 4)) : 0 < r ∧ 8 ∣ r :=
  (ordinary_prefix o).cyclic_minimal ht hg

end
end TorsionRealization
