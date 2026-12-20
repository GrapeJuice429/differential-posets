import CritReading
import CritSort

/-!
# Computing the invariant factors from the bounded matrix family

Use the smaller monic relation in each block. Repeated blocks use the
same matrix and the same list of Smith orders. Flatten the lists with
all repetitions, then perform the gcd/lcm steps of `CritSort`.
-/

namespace Critical.Reading
open Polynomial Finset
open scoped Classical
noncomputable section

structure Data where
  size : ℕ
  matrix : Matrix (Fin size) (Fin size) ℤ

namespace Data

abbrev group (A : Data) := Coker A.matrix.mulVecLin

def orders (A : Data) : Fin A.size → ℕ := (matrix_smith A.matrix).choose

theorem smith (A : Data) : Smith A.matrix.mulVecLin A.orders := (matrix_smith A.matrix).choose_spec

theorem positive {A : Data} (h : A.matrix.det ≠ 0) (i : Fin A.size) : 0 < A.orders i := by
  have he : A.matrix.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h
  rw [abs_det_card, Nat.card_congr A.smith.cokernel.some.toEquiv, Nat.card_pi] at he
  simp_rw [Nat.card_zmod] at he
  exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mp he i (mem_univ _))

end Data

variable {P Q F : ℤ[X]} {p : ℕ → ℕ} {r n : ℕ}

/-- A deterministic choice of the smaller monic relation. -/
def chooseMatrix (P Q : ℤ[X]) : Data :=
  if Q.Monic ∧ Q.natDegree < P.natDegree then ⟨_,companionBlock Q P⟩
  else ⟨_,companionBlock P Q⟩

theorem choice_size (P Q : ℤ[X]) : (chooseMatrix P Q).size ≤ P.natDegree := by
  unfold chooseMatrix
  split
  · rename_i h
    exact h.2.le
  · exact le_rfl

theorem choice_size_right (P : ℤ[X]) (h : Q.Monic) :
    (chooseMatrix P Q).size ≤ Q.natDegree := by
  unfold chooseMatrix
  split
  · exact le_rfl
  · rename_i hh
    exact le_of_not_gt (fun he => hh ⟨h,he⟩)

theorem choice_group (hp : P.Monic) (Q : ℤ[X]) :
    Nonempty ((chooseMatrix P Q).group ≃ₗ[ℤ] Block P Q) := by
  unfold chooseMatrix
  by_cases h : Q.Monic ∧ Q.natDegree < P.natDegree
  · rw [if_pos h]
    exact ⟨(companion_cokernel h.1 P).some.trans (blockComm _ _)⟩
  · rw [if_neg h]
    exact companion_cokernel hp _

theorem choice_det (hp : P.Monic) [Finite (Block P Q)] :
    (chooseMatrix P Q).matrix.det ≠ 0 := by
  have h := abs_det_card (chooseMatrix P Q).matrix
  rw [Nat.card_congr (choice_group hp Q).some.toEquiv] at h
  exact Int.natAbs_ne_zero.mp (h.trans_ne Nat.card_pos.ne')

/-- The distinguished index `none` selects the shortened block. -/
abbrev Index (p : ℕ → ℕ) (n : ℕ) := Option (Fin (maxGap p n - 1))

def matrices (p : ℕ → ℕ) (r n : ℕ) (F : ℤ[X]) : Index p n → Data
  | none => chooseMatrix (shortPoly p r n) (shortRelation r n F)
  | some i => chooseMatrix (levelPoly p r n (i.val+1)) (centered r n F)

theorem distinct (hp : p 0 = 1) (r n : ℕ) (F : ℤ[X]) :
    (univ.image (matrices p r n F)).card ≤ n+1 := by
  let S := univ.image (fun i : Fin (maxGap p n - 1) => levelPoly p r n (i.val+1))
  let f := fun Q => chooseMatrix Q (centered r n F)
  have h : univ.image (matrices p r n F) ⊆ insert (matrices p r n F none) (S.image f) := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    cases i with
    | none => exact mem_insert_self _ _
    | some i =>
      exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩)
  exact (card_le_card h).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (tail_distinct hp r n)) 1))

theorem size (hp : p 0 = 1) (r n : ℕ) (F : ℤ[X]) (i : Index p n) :
    (matrices p r n F i).size ≤ n := by
  cases i with
  | none => exact (choice_size _ _).trans (shortPoly_size _ _ _)
  | some i => exact (choice_size _ _).trans (tail_size hp _ _ _)

theorem word_size (w : Walk n n) (h : 0 < w.downs) (r : ℕ) (i : Index p n) :
    (matrices p r n (w.poly r) i).size ≤ if i = none then w.downs - 1 else w.downs := by
  have hw : 0 < (w.poly r).natDegree := by rwa [Walk.natDegree_poly]
  cases i with
  | none =>
    obtain ⟨hm,hd⟩ := shortRelation_size (w.monic r) hw r n
    rw [matrices,if_pos rfl,← w.natDegree_poly r,← hd]
    exact choice_size_right _ hm
  | some i =>
    rw [matrices,if_neg (by simp),← w.natDegree_poly r,← centered_degree r n]
    exact choice_size_right _ (centered_monic (w.monic r) hw _ _)

theorem nonsingular (hp : p 0 = 1) (h : TopValue r n F) (i : Index p n) :
    (matrices p r n F i).matrix.det ≠ 0 := by
  cases i with
  | none =>
    letI : Finite (Block (shortPoly p r n) (shortRelation r n F)) := block_finite _ _ _ (h.short_ne p)
    exact choice_det (shortPoly_monic _ _ _)
  | some i =>
    letI : Finite (Block (levelPoly p r n (i.val+1)) (centered r n F)) :=
      block_finite _ _ _ (h.tail_ne hp i.val)
    exact choice_det (levelPoly_monic _ _ _ _)

theorem presentation (p : ℕ → ℕ) (r n : ℕ) (F : ℤ[X]) :
    Nonempty ((∀ i, (matrices p r n F i).group) ≃ₗ[ℤ] criticalBlocks p r n F) := by
  let e := LinearEquiv.piOptionEquivProd ℤ (M := fun i => (matrices p r n F i).group)
  exact ⟨e.trans ((choice_group (shortPoly_monic p r n) _).some.prodCongr
    (LinearEquiv.piCongrRight fun i => (choice_group (levelPoly_monic p r n (i.val+1)) _).some))⟩

variable {ι : Type} [Fintype ι]

abbrev Entries (A : ι → Data) := Σ i, Fin (A i).size

def flatten (A : ι → Data) : Fin (Fintype.card (Entries A)) → ℕ :=
  fun i => let j := (Fintype.equivFin (Entries A)).symm i
           (A j.1).orders j.2

theorem flatten_equiv (A : ι → Data) :
    Nonempty ((∀ i, (A i).group) ≃ₗ[ℤ] Invariants (flatten A)) := by
  let e := LinearEquiv.piCongrRight (fun i => (A i).smith.cokernel.some)
  let f := LinearEquiv.piCurry ℤ (fun i j => ZMod ((A i).orders j))
  let g := LinearEquiv.piCongrLeft ℤ (fun j : Entries A => ZMod ((A j.1).orders j.2))
    (Fintype.equivFin (Entries A)).symm
  exact ⟨(e.trans f.symm).trans g.symm⟩

/-- Invariant-factor algorithm for the entire block formula, using a
single common sequence of reductions for all summands. -/
theorem factors (hp : p 0 = 1) (h : TopValue r n F) :
    ∃ t, Relation.ReflTransGen (fun a b => Combine.Step b a) (flatten (matrices p r n F)) t ∧
      DivChain (t ∘ Tuple.sort t) ∧
      Nonempty (criticalBlocks p r n F ≃ₗ[ℤ] Invariants (t ∘ Tuple.sort t)) := by
  have hpos : ∀ i, 0 < flatten (matrices p r n F) i :=
    fun _ => Data.positive (nonsingular hp h _) _
  obtain ⟨t,ht,hc,he⟩ := Combine.combine hpos
  exact ⟨t,ht,hc,⟨(presentation p r n F).some.symm.trans
    ((flatten_equiv _).some.trans he.some)⟩⟩

end
end Critical.Reading
