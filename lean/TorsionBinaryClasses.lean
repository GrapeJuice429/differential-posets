import TorsionRankOne

/-!
# Exactly four marked pairings with a subgroup of order two

Every choice of the lift of the nontrivial dual character has the same
norm. Its numerator modulo four is a complete invariant. The two planes
and the two signed cyclic pairings give the four values.
-/

namespace TorsionRealization.RankOne
noncomputable section
open Function Matrix

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] {X : Marked G} {Y : Marked G'}

abbrev BinaryLift (X : Marked G) := Lifts X (fun _ : Unit => 2)

/-- A norm of the unique nontrivial dual character, in units of one quarter. -/
def HasResidue (X : Marked G) (j : ZMod 4) : Prop :=
  ∃ P : BinaryLift X, X.form (P.y ()) (P.y ()) = zchar 4 j

theorem binary_coordinate_eq (P Q : BinaryLift X) (a : X.H) :
    P.coords a () = Q.coords a () := by
  by_cases h : a = 0
  · rw [h, map_zero, map_zero]
  have hn (L : BinaryLift X) : L.coords a () ≠ 0 := by
    intro he
    apply h
    apply L.coords.injective
    rw [map_zero]
    funext u
    cases u
    exact he
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact (one _ (hn P)).trans (one _ (hn Q)).symm

theorem binary_norm_eq (P Q : BinaryLift X) :
    X.form (P.y ()) (P.y ()) = X.form (Q.y ()) (Q.y ()) := by
  let d := P.y () - Q.y ()
  have hd : d ∈ X.H := by
    apply (X.self_perp _).mpr
    intro a
    rw [show d = _ from rfl, map_sub, AddMonoidHom.sub_apply, P.test, Q.test,
      binary_coordinate_eq P Q, sub_self]
  have h2 : X.form (Q.y ()) d + X.form (Q.y ()) d = 0 := by
    rw [← AddMonoidHom.add_apply, ← map_add, ← two_nsmul]
    exact X.isotropic ⟨_, Q.multiple_mem ()⟩ ⟨_, hd⟩
  have h0 : X.form d d = 0 := X.isotropic ⟨_, hd⟩ ⟨_, hd⟩
  have he : P.y () = Q.y () + d := by unfold d; abel
  rw [he, map_add X.form, AddMonoidHom.add_apply, map_add, map_add, h0, X.symm d, add_zero, add_assoc,
    h2, add_zero]

theorem residue_unique {j k : ZMod 4} (hj : HasResidue X j) (hk : HasResidue X k) : j = k := by
  obtain ⟨P, hp⟩ := hj
  obtain ⟨Q, hq⟩ := hk
  exact zchar_injective (by decide) (hp.symm.trans ((binary_norm_eq P Q).trans hq))

theorem residue_exists (e : X.H ≃+ ZMod 2) : ∃! j, HasResidue X j := by
  obtain ⟨P, _⟩ := Lifts.exists_coords (e.trans (unitCoords 2))
  obtain ⟨m, hm⟩ := qz_numerator (n := 4) (by decide) (P.pairing_killed () ())
  have h : HasResidue X (m : ZMod 4) := ⟨P, by rw [zchar_int]; exact hm.symm⟩
  exact ⟨_, h, fun _ hh => residue_unique hh h⟩

theorem HasResidue.map {j : ZMod 4} (hj : HasResidue X j) (f : Isometry X Y) :
    HasResidue Y j := by
  obtain ⟨P, hp⟩ := hj
  let Q : BinaryLift Y := {
    coords := f.markEquiv.symm.trans P.coords
    y i := f.toAddEquiv (P.y i)
    test := by
      intro i h
      obtain ⟨a, rfl⟩ := f.markEquiv.surjective h
      rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
      exact (f.pairing (P.y i) a).trans (P.test i a) }
  exact ⟨Q, (f.pairing _ _).trans hp⟩

theorem residue_classification {j k : ZMod 4} (hj : HasResidue X j) (hk : HasResidue Y k) :
    Nonempty (Isometry X Y) ↔ j = k := by
  constructor
  · rintro ⟨f⟩
    exact residue_unique (hj.map f) hk
  · rintro rfl
    obtain ⟨P, hp⟩ := hj
    obtain ⟨Q, hq⟩ := hk
    exact ⟨P.isometry Q (fun _ _ => hq.trans hp.symm) (fun _ => by decide)⟩

theorem plane_residue (k : ℤ) :
    HasResidue (plane 2 (by decide) k) ((2 * k : ℤ) : ZMod 4) := by
  let P := oneLift _ (planeMark 2 (by decide) k) ((0 : ℤ), 1) (plane_test _ _ _)
  refine ⟨P, ?_⟩
  change (plane 2 _ k).form ((0 : ℤ), 1) ((0 : ℤ), 1) = _
  rw [plane_norm, zchar_int]
  apply congrArg
  push_cast
  ring

theorem positive_residue : HasResidue (squareCyclic 2 (by decide)) 1 := by
  let P := oneLift _ (squareCyclicMark 2 (by decide)) 1 (cyclic_test _)
  refine ⟨P, ?_⟩
  change (squareCyclic 2 _).form 1 1 = _
  rw [cyclic_norm, zchar_one]
  norm_num

theorem negative_residue : HasResidue (squareCyclic 2 (by decide)).negate (-1) := by
  let P := oneLift (squareCyclic 2 (by decide)).negate (squareCyclicMark 2 (by decide)) (-1) (negative_test _)
  refine ⟨P, ?_⟩
  change (squareCyclic 2 _).negate.form (-1) (-1) = _
  rw [negative_norm, neg_div, map_neg, map_neg, zchar_one]
  norm_num

theorem all_binary_residues (j : ZMod 4) :
    ∃ (G : Type) (_ : AddCommGroup G) (X : Marked G), HasResidue X j := by
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = -1) j with rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, by simpa using plane_residue 0⟩
  · exact ⟨_, _, _, positive_residue⟩
  · exact ⟨_, _, _, by simpa using plane_residue 1⟩
  · exact ⟨_, _, _, negative_residue⟩

variable {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]

theorem gram_residue (C : Matrix B V ℤ) (hC : Injective C.mulVecLin) (e : Cok Cᵀ ≃+ ZMod 2)
    (v : V → ℤ) (hv : ∀ i, (v i : ZMod 2) = e (cls C i)) :
    HasResidue (gramMarked C hC) (norm v : ZMod 4) := by
  let P := gramLifts C hC (e.trans (unitCoords 2)) (fun i _ => v i) (fun i _ => hv i)
  have hh : P.HasNumerator (outerSum (fun i (_ : Unit) => v i)) :=
    gramLifts_numerator C hC _ _ _
  refine ⟨P, ?_⟩
  rw [hh () (), zchar_int]
  unfold norm
  simp only [outerSum_apply]
  norm_num

end
end TorsionRealization.RankOne
