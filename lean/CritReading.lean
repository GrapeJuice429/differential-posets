import CritQuadratic

/-!
# Matrix sizes and multiplicities

The distinct tail matrices can be indexed by the positive gaps after
the bottom rank. There is one additional first matrix. For a single word
we may use the monic word relation as modulus instead.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {p : ℕ → ℕ} {r n a : ℕ} {F : ℤ[X]}

theorem shortPoly_monic (p : ℕ → ℕ) (r n : ℕ) : (shortPoly p r n).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem shortPoly_size (p : ℕ → ℕ) (r n : ℕ) : (shortPoly p r n).natDegree ≤ n := by
  rw [shortPoly,natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
  have hs : (levels p n 0).erase 0 ⊆ (range (n+1)).erase 0 :=
    erase_subset_erase _ (filter_subset _ _)
  exact (card_le_card hs).trans (by simp)

theorem tail_size (hp : p 0 = 1) (r n a : ℕ) :
    (levelPoly p r n (a+1)).natDegree ≤ n := by
  have hs : levels p n (a+1) ⊆ (range (n+1)).erase 0 := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_levels.mp hi
    exact mem_erase.mpr ⟨fun h => by subst i; simp [gap_at_zero,hp] at hg,mem_range.mpr (by omega)⟩
  rw [levelPoly_degree]
  exact (card_le_card hs).trans (by simp)

theorem shortRelation_size (h : F.Monic) (hk : 0 < F.natDegree) (r n : ℕ) :
    (shortRelation r n F).Monic ∧ (shortRelation r n F).natDegree = F.natDegree - 1 := by
  have he := centered_monic h hk r n
  rw [centered_factor] at he
  have hm := (monic_X_sub_C _).of_mul_monic_left he
  have hd := centered_degree r n F
  rw [centered_factor,natDegree_mul (monic_X_sub_C _).ne_zero hm.ne_zero,
    natDegree_X_sub_C] at hd
  exact ⟨hm,by omega⟩

theorem level_repeated (hp : p 0 = 1) (ha : a+1 < maxGap p n) :
    ∃ j ∈ (range (n+1)).erase 0, a+1 < gap p j ∧
      levels p n (a+1) = levels p n (gap p j-1) := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (range (n+1)) (nonempty_range_iff.mpr (by omega)) (gap p)
  have hi' : i ∈ levels p n (a+1) :=
    mem_filter.mpr ⟨hi,lt_of_lt_of_eq ha he⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image _ (gap p) ⟨i,hi'⟩
  obtain ⟨hj,hg⟩ := mem_levels.mp hj
  refine ⟨j,mem_erase.mpr ⟨fun h => by subst j; simp [gap_at_zero,hp] at hg,
    mem_range.mpr (by omega)⟩,hg,?_⟩
  ext k
  rw [mem_levels,mem_levels]
  constructor
  · intro h
    have := hmin k (mem_levels.mpr h)
    omega
  · omega

/-- The unrepeated list of moduli for the tail has size at most `n`. -/
theorem tail_distinct (hp : p 0 = 1) (r n : ℕ) :
    (univ.image (fun i : Fin (maxGap p n-1) => levelPoly p r n (i.val+1))).card ≤ n := by
  let s := (range (n+1)).erase 0
  have hs : (univ.image (fun i : Fin (maxGap p n-1) => levelPoly p r n (i.val+1))) ⊆
      s.image (fun j => levelPoly p r n (gap p j - 1)) := by
    intro P hP
    obtain ⟨i,_,rfl⟩ := mem_image.mp hP
    obtain ⟨j,hj,_,he⟩ := level_repeated hp (by omega : i.val+1 < maxGap p n)
    exact mem_image.mpr ⟨j,hj,by rw [levelPoly,levelPoly,he]⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp [s]))

theorem first_nonsingular (h : TopValue r n F) (p : ℕ → ℕ) :
    (companionBlock (shortPoly p r n) (shortRelation r n F)).det ≠ 0 := by
  letI : Finite (Block (shortPoly p r n) (shortRelation r n F)) :=
    block_finite _ _ _ (h.short_ne p)
  exact companion_nonsingular (shortPoly_monic _ _ _)

theorem tail_nonsingular (hp : p 0 = 1) (h : TopValue r n F) (a : ℕ) :
    (companionBlock (levelPoly p r n (a+1)) (centered r n F)).det ≠ 0 := by
  letI : Finite (Block (levelPoly p r n (a+1)) (centered r n F)) :=
    block_finite _ _ _ (h.tail_ne hp a)
  exact companion_nonsingular (levelPoly_monic _ _ _ _)

/-- Two monic relations may be interchanged to use the smaller matrix. -/
theorem smaller_matrix {P Q : ℤ[X]} (hp : P.Monic) (hq : Q.Monic) :
    ∃ k ≤ min P.natDegree Q.natDegree, ∃ A : Matrix (Fin k) (Fin k) ℤ,
      Nonempty (Coker A.mulVecLin ≃ₗ[ℤ] Block P Q) := by
  rcases le_total P.natDegree Q.natDegree with h|h
  · exact ⟨_,le_min le_rfl h,_,companion_cokernel hp Q⟩
  · exact ⟨_,le_min h le_rfl,_,⟨(companion_cokernel hq P).some.trans (blockComm _ _)⟩⟩

theorem word_first_matrix (w : Walk n n) (hw : 0 < w.downs) (p : ℕ → ℕ) (r : ℕ) :
    ∃ k ≤ min n (w.downs-1), ∃ A : Matrix (Fin k) (Fin k) ℤ,
      Nonempty (Coker A.mulVecLin ≃ₗ[ℤ] Block (shortPoly p r n) (shortRelation r n (w.poly r))) := by
  obtain ⟨hm,hd⟩ := shortRelation_size (w.monic r) (by rwa [w.natDegree_poly]) r n
  obtain ⟨k,hk,h⟩ := smaller_matrix (shortPoly_monic p r n) hm
  rw [hd,w.natDegree_poly] at hk
  exact ⟨k,hk.trans (min_le_min (shortPoly_size _ _ _) le_rfl),h⟩

theorem word_tail_matrix (w : Walk n n) (hw : 0 < w.downs) (hp : p 0 = 1) (r a : ℕ) :
    ∃ k ≤ min n w.downs, ∃ A : Matrix (Fin k) (Fin k) ℤ,
      Nonempty (Coker A.mulVecLin ≃ₗ[ℤ] Block (levelPoly p r n (a+1)) (centered r n (w.poly r))) := by
  obtain ⟨k,hk,h⟩ := smaller_matrix (levelPoly_monic p r n (a+1))
    (centered_monic (w.monic r) (by rwa [w.natDegree_poly]) r n)
  rw [centered_degree,w.natDegree_poly] at hk
  exact ⟨k,hk.trans (min_le_min (tail_size hp _ _ _) le_rfl),h⟩

theorem centered_square (r n : ℕ) :
    centered r n (X^2) = quadratic ((r : ℤ)*n) (-((r : ℤ)*n)) := by
  rw [centered,eval_pow,eval_X,quadratic,_root_.map_neg,_root_.map_pow]
  ring

theorem centered_falling_two (r n : ℕ) :
    centered r n (falling r 2) = quadratic ((r : ℤ)*n) ((r : ℤ)-(r : ℤ)*n) := by
  have he : falling r 2 = X * (X-C (r : ℤ)) := by
    rw [falling_succ,falling_succ,falling_zero]
    simp
  rw [he,centered,eval_mul,eval_sub,eval_X,eval_C,quadratic]
  simp only [_root_.map_sub,_root_.map_mul]
  ring

end Critical
