import SmallCounting

/-!
# Annihilation of up-map torsion and modular tests

The canonical labeling already takes values in the actual transpose
cokernel. Its point and line identities force this whole group, hence
the torsion of the up-map cokernel, to be killed by the parameter.
The modular isomorphism then tests individual torsion elements.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

namespace Prefix
open Small

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] [DecidableEq P] [DecidableEq V]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} {r n : ℕ} (h : Prefix r D C)

include h

theorem annihilate_transpose (x : Cok Cᵀ) : r • x = 0 := by
  have he : r • AddMonoidHom.id (Cok Cᵀ) = 0 := by
    apply Presentation.ext C
    intro i
    rw [AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, AddMonoidHom.zero_apply]
    exact (canonical_solution h).annihilate i
  exact DFunLike.congr_fun he x

theorem annihilate (x : TorCok C) : r • x = 0 := by
  apply (torCokTranspose C h.injective).injective
  rw [map_nsmul, map_zero, h.annihilate_transpose]

omit [Fintype P] [DecidableEq P] h in
theorem label_nonzero {G : Type*} [AddCommGroup G] [Nontrivial G] (e : Cok Cᵀ ≃+ G) :
    (fun i => e (cls C i)) ≠ 0 := by
  intro hz
  have he : e.toAddMonoidHom = 0 := Presentation.ext C (fun i => congrFun hz i)
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  obtain ⟨y, rfl⟩ := e.surjective x
  exact hx (DFunLike.congr_fun he y)

theorem labeled {G : Type*} [AddCommGroup G] (e : Cok Cᵀ ≃+ G) :
    (ofPrefix h).Solution (fun i => e (cls C i)) :=
  (canonical_solution h).map e.toAddMonoidHom

/-- A torsion element killed by `n` corresponds to a true solution modulo `n`. -/
def solutionOf (hn : 0 < n) (x : TorCok C) (hx : n • x = 0) : V → ZMod n :=
  (kernelEquivTorsion n C h.injective hn).symm
    ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩

theorem solutionOf_valid (hn : 0 < n) (x : TorCok C) (hx : n • x = 0) :
    (ofPrefix h).Solution (h.solutionOf hn x hx) :=
  (solution_kernel_iff h n _).mpr (Subtype.property _)

theorem solutionOf_mul {m : ℕ} (hn : 0 < n) (x : TorCok C) (hx : n • x = 0) :
    m • h.solutionOf hn x hx = 0 ↔ m • x = 0 := by
  let z : AddSubgroup.torsionBy (TorCok C) (n : ℤ) :=
    ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
  let f := (kernelEquivTorsion n C h.injective hn).symm
  have h₁ : m • h.solutionOf hn x hx = 0 ↔ m • f z = 0 :=
    ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
  have h₂ : m • z = 0 ↔ m • x = 0 :=
    ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  rw [h₁, ← map_nsmul, map_eq_zero_iff f f.injective, h₂]

theorem solutionOf_zero (hn : 0 < n) (x : TorCok C) (hx : n • x = 0) :
    h.solutionOf hn x hx = 0 ↔ x = 0 := by
  simpa using h.solutionOf_mul (m := 1) hn x hx

theorem solutionOf_eq (hn : 0 < n) {x y : TorCok C} (hx : n • x = 0) (hy : n • y = 0) :
    h.solutionOf hn x hx = h.solutionOf hn y hy ↔ x = y := by
  refine ⟨fun he => ?_, fun he => by subst y; rfl⟩
  exact congrArg Subtype.val ((kernelEquivTorsion n C h.injective hn).symm.injective
    (Subtype.ext he))

theorem solutionOf_neg (hn : 0 < n) {x y : TorCok C} (hx : n • x = 0) (hy : n • y = 0) :
    h.solutionOf hn x hx = -h.solutionOf hn y hy ↔ x = -y := by
  have h' : n • -y = 0 := by rw [smul_neg, hy, neg_zero]
  rw [← h.solutionOf_eq hn hx h']
  have he : h.solutionOf hn (-y) h' = -h.solutionOf hn y hy :=
    congrArg Subtype.val (map_neg (kernelEquivTorsion n C h.injective hn).symm
      (show AddSubgroup.torsionBy (TorCok C) (n : ℤ) from ⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr hy⟩))
  rw [he]

theorem no_torsion_of_no_solutions (hn : 0 < n)
    (hs : ∀ a : V → ZMod n, (ofPrefix h).Solution a → a = 0)
    {x : TorCok C} (hx : n • x = 0) : x = 0 :=
  (h.solutionOf_zero hn x hx).mp (hs _ (h.solutionOf_valid hn x hx))

theorem gram_subsingleton (ht : Subsingleton (TorCok C)) :
    Subsingleton (TorCok (C * Cᵀ)) := by
  have hc := gram_card C h.injective
  rw [Nat.card_unique (α := TorCok C), one_pow] at hc
  exact (Nat.card_eq_one_iff_unique.mp hc).1

end Prefix
end
end TorsionRealization
