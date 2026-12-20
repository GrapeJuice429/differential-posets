import TorsionPlanes

/-!
# Reconstructing the pairing from a single integral label vector

For a cyclic transpose cokernel, the norm of a lift is the squared
length of the integral labels divided by the square of the order.
Changing a lift in the marked plane adds twice the chosen coordinate
to its numerator over the order.
-/

namespace TorsionRealization.RankOne
noncomputable section
open Function Matrix

variable {G B V : Type*} [AddCommGroup G] {n : ℕ}

def unitCoords (n : ℕ) : ZMod n ≃+ CyclicProd (fun _ : Unit => n) where
  toFun x _ := x
  invFun x := x ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def oneLift (X : Marked G) (u : X.H ≃+ ZMod n) (y : G)
    (ht : ∀ h : X.H, X.form y h = zchar n (u h)) :
    Lifts X (fun _ : Unit => n) where
  coords := u.trans (unitCoords n)
  y _ := y
  test _ := ht

theorem plane_test (hn : 0 < n) (k t : ℤ) (h : (plane n hn k).H) :
    (plane n hn k).form (t, 1) h = zchar n (planeMark n hn k h) := by
  have hs : h.val.2 = 0 := h.2
  change zchar n (t * h.val.2 + 1 * h.val.1 + k * 1 * h.val.2) = zchar n h.val.1
  simp [hs]

theorem plane_norm (hn : 0 < n) (k t : ℤ) :
    (plane n hn k).form (t, 1) (t, 1) = qz ((2 * t + k : ℤ) / (n : ℚ)) := by
  rw [plane_apply, ← zchar_int]
  apply congrArg
  simp
  ring

theorem cyclic_test (hn : 0 < n) (h : (squareCyclic n hn).H) :
    (squareCyclic n hn).form 1 h = zchar n (squareCyclicMark n hn h) := by
  obtain ⟨x, rfl⟩ := (squareCyclicMark n hn).symm.surjective h
  rw [AddEquiv.apply_symm_apply]
  change zform (n ^ 2) 1 (squareScale n x) = zchar n x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [zform_apply, one_mul, squareScale_int, zchar_int, zchar_int]
  apply congrArg
  push_cast
  have hne : (n : ℚ) ≠ 0 := by positivity
  field_simp

theorem cyclic_norm (hn : 0 < n) :
    (squareCyclic n hn).form 1 1 = qz (1 / ((n : ℚ) * n)) := by
  change zform (n ^ 2) 1 1 = _
  rw [zform_apply, one_mul, zchar_one, Nat.cast_pow, sq]

theorem negative_test (hn : 0 < n) (h : (squareCyclic n hn).negate.H) :
    (squareCyclic n hn).negate.form (-1) h = zchar n (squareCyclicMark n hn h) := by
  change -(squareCyclic n hn).form (-1) h = _
  rw [map_neg, AddMonoidHom.neg_apply, neg_neg]
  exact cyclic_test hn h

theorem negative_norm (hn : 0 < n) :
    (squareCyclic n hn).negate.form (-1) (-1) = qz (-1 / ((n : ℚ) * n)) := by
  change -(squareCyclic n hn).form (-1) (-1) = _
  rw [map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg, cyclic_norm, neg_div, map_neg]

variable [Fintype B] [Fintype V] [DecidableEq V]

def norm (v : V → ℤ) : ℤ := ∑ i, v i * v i

variable (C : Matrix B V ℤ) (hC : Injective C.mulVecLin)
  (e : Cok Cᵀ ≃+ ZMod n) (v : V → ℤ) (hv : ∀ i, (v i : ZMod n) = e (cls C i))

include hv

theorem isometry (hn : 1 < n) (X : Marked G) (u : X.H ≃+ ZMod n) (y : G)
    (ht : ∀ h : X.H, X.form y h = zchar n (u h)) {w : ℤ}
    (hw : norm v ≡ w [ZMOD (n : ℤ) ^ 2])
    (hyy : X.form y y = qz (w / ((n : ℚ) * n))) :
    Nonempty (Isometry (gramMarked C hC) X) := by
  let P := oneLift X u y ht
  let M : Matrix Unit Unit ℤ := Matrix.of fun _ _ => w
  have hp : P.HasNumerator M := fun _ _ => hyy
  obtain ⟨f, _⟩ := isometry_of_numerator P (fun _ => hn) hp C hC (e.trans u.symm)
    (fun i _ => v i) n (fun _ => dvd_refl _) (fun i _ => by
      change (v i : ZMod n) = u (u.symm (e (cls C i)))
      rw [u.apply_symm_apply, hv]) (fun _ _ => hw)
  exact ⟨f⟩

theorem cyclic (hn : 1 < n) (hw : norm v ≡ 1 [ZMOD (n : ℤ) ^ 2]) :
    Nonempty (Isometry (gramMarked C hC) (squareCyclic n (by omega))) := by
  exact isometry C hC e v hv hn _ (squareCyclicMark n (by omega)) 1
    (cyclic_test _) hw (by simpa using cyclic_norm (n := n) (by omega))

theorem negative (hn : 1 < n) (hw : norm v ≡ -1 [ZMOD (n : ℤ) ^ 2]) :
    Nonempty (Isometry (gramMarked C hC) (squareCyclic n (by omega)).negate) := by
  exact isometry C hC e v hv hn _ (squareCyclicMark n (by omega)) (-1)
    (negative_test _) hw (by simpa using negative_norm (n := n) (by omega))

theorem plane_iso (hn : 1 < n) (k t : ℤ)
    (hw : norm v ≡ (2 * t + k) * n [ZMOD (n : ℤ) ^ 2]) :
    Nonempty (Isometry (gramMarked C hC) (plane n (by omega) k)) := by
  refine isometry C hC e v hv hn _ (planeMark n (by omega) k) (t, 1)
    (plane_test _ _ _) hw ?_
  rw [plane_norm]
  apply congrArg
  push_cast
  have hne : (n : ℚ) ≠ 0 := by positivity
  field_simp

theorem plane_unshifted (hn : 1 < n) (k : ℤ)
    (hw : norm v ≡ k * n [ZMOD (n : ℤ) ^ 2]) :
    Nonempty (Isometry (gramMarked C hC) (plane n (by omega) k)) :=
  plane_iso C hC e v hv hn k 0 (by simpa using hw)

theorem odd_plane [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hw : (n : ℤ) ∣ norm v) :
    Nonempty (Isometry (gramMarked C hC) (plane n (NeZero.pos n) 0)) := by
  obtain ⟨k, hk⟩ := hw
  obtain ⟨m, hm⟩ := ho
  apply plane_iso C hC e v hv hn 0 (((m : ℤ) + 1) * k)
  rw [Int.modEq_iff_dvd, hk]
  refine ⟨k, ?_⟩
  have h : (n : ℤ) = 2 * m + 1 := by exact_mod_cast hm
  rw [h]
  ring

end
end TorsionRealization.RankOne
