import TorsionForest
import BlocksRelations

/-!
# Signed projection to the surviving roots

The matrix of selected relations has one pair row for each nonroot,
a singleton for each pinned root and a zero row for every retained
root. Its row space is exactly the kernel of the signed projection.
-/
namespace TorsionRealization.Compression.Forest
open Matrix Function Finset
open scoped Classical
noncomputable section

variable {B V : Type} [DecidableEq V] (C : Matrix B V ℤ)

def basisAt (i : V) : Retained C → ℤ :=
  if h : i = root C i ∧ ¬pin C i then Pi.single ⟨i,h⟩ 1 else 0

def column (i : V) : Retained C → ℤ := ((-1 : ℤ) ^ depth C i) • basisAt C (root C i)

def projection : Matrix (Retained C) V ℤ := Matrix.of fun a i => column C i a

def relations : Matrix V V ℤ := Matrix.of fun i =>
  if i = root C i then
    if pin C i then Pi.single i 1 else 0
  else Pi.single i 1 + Pi.single (parent C i) 1

lemma relations_eq (i : V) : relations C i =
    if i = root C i then
      if pin C i then Pi.single i 1 else 0
    else Pi.single i 1 + Pi.single (parent C i) 1 := rfl

lemma relations_row (i : V) : relations C i = 0 ∨ ∃ b, C b = relations C i := by
  rw [relations_eq]
  split
  · split
    · rename_i hp
      exact .inr hp
    exact .inl rfl
  · rename_i ne
    exact .inr (parent_pair C ne).2

lemma column_root {i} (h : i = root C i) : column C i = basisAt C i := by
  rw [column,(depth_zero C).mpr h,pow_zero,one_smul]
  exact congrArg (basisAt C) h.symm

lemma column_retained (a : Retained C) : column C a.val = Pi.single a 1 := by
  rw [column_root C a.property.1,basisAt,dif_pos a.property]

lemma column_pinned {i} (h : pin C i) : column C i = 0 := by
  have no : ¬(root C i = root C (root C i) ∧ ¬pin C (root C i)) :=
    fun e => e.2 (root_pinned C h)
  rw [column,basisAt,dif_neg no,smul_zero]

lemma column_parent {i} (ne : i ≠ root C i) : column C i = -column C (parent C i) := by
  rw [column,column,parent_depth C ne,same_root C (parent_pair C ne),pow_succ,
    mul_neg_one,neg_smul]

lemma signed (i : V) : column C i = 0 ∨
    ∃ a : Retained C, column C i = Pi.single a 1 ∨ column C i = -Pi.single a 1 := by
  induction i using WellFounded.induction (measure (depth C)).wf with
  | h i ih =>
    by_cases e : i = root C i
    · by_cases hp : pin C i
      · exact .inl (column_pinned C hp)
      exact .inr ⟨⟨i,e,hp⟩,.inl (column_retained C ⟨i,e,hp⟩)⟩
    · have lt : depth C (parent C i) < depth C i := by rw [parent_depth C e]; omega
      rw [column_parent C e]
      rcases ih _ lt with hz | ⟨a,ha|ha⟩
      · exact .inl (by rw [hz,neg_zero])
      · exact .inr ⟨a,.inr (congrArg Neg.neg ha)⟩
      exact .inr ⟨a,.inl (by rw [ha,neg_neg])⟩

variable [Fintype V]

lemma projection_basis (i : V) : (projection C).mulVecLin (Pi.single i 1) = column C i := by
  rw [mulVecLin_apply,mulVec_single_one]
  rfl

def sectionMap : (Retained C → ℤ) →ₗ[ℤ] (V → ℤ) :=
  Fintype.linearCombination ℤ (fun a : Retained C => Pi.single a.val 1)

lemma section_basis (a : Retained C) : sectionMap C (Pi.single a 1) = Pi.single a.val 1 := by
  simp [sectionMap,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]

lemma decompose {I : Type} [Fintype I] [DecidableEq I] (x : I → ℤ) :
    ∑ i, x i • (Pi.single i 1 : I → ℤ) = x := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

lemma section_right (x : Retained C → ℤ) :
    (projection C).mulVecLin (sectionMap C x) = x := by
  rw [sectionMap,Fintype.linearCombination_apply,map_sum]
  simp_rw [map_smul,projection_basis,column_retained]
  exact decompose x

theorem onto : Surjective (projection C).mulVecLin := fun x => ⟨_,section_right C x⟩

lemma selected (i : V) : relations C i ∈ LinearMap.range (relations C)ᵀ.mulVecLin := by
  refine ⟨Pi.single i 1,?_⟩
  rw [mulVecLin_apply,mulVec_single_one]
  rfl

lemma eliminate (i : V) :
    (Pi.single i 1 : V → ℤ) - sectionMap C (column C i) ∈
      LinearMap.range (relations C)ᵀ.mulVecLin := by
  let W := LinearMap.range (relations C)ᵀ.mulVecLin
  induction i using WellFounded.induction (measure (depth C)).wf with
  | h i ih =>
    by_cases e : i = root C i
    · by_cases hp : pin C i
      · rw [column_pinned C hp,map_zero,sub_zero]
        simpa only [relations_eq,if_pos e,if_pos hp] using selected C i
      let a : Retained C := ⟨i,e,hp⟩
      rw [column_retained C a,section_basis,show a.val = i from rfl,sub_self]
      exact W.zero_mem
    have lt : depth C (parent C i) < depth C i := by rw [parent_depth C e]; omega
    have k := W.sub_mem (selected C i) (ih _ lt)
    rw [column_parent C e,map_neg]
    rw [relations_eq,if_neg e] at k
    convert k using 1
    abel

theorem kernel : LinearMap.ker (projection C).mulVecLin = LinearMap.range (relations C)ᵀ.mulVecLin := by
  apply le_antisymm
  · intro x hx
    let W := LinearMap.range (relations C)ᵀ.mulVecLin
    have h := W.sum_mem (t := univ) (fun i _ => W.smul_mem (x i) (eliminate C i))
    simp_rw [smul_sub,← projection_basis,← map_smul] at h
    rw [sum_sub_distrib,← map_sum,← map_sum,decompose,LinearMap.mem_ker.mp hx,map_zero,sub_zero] at h
    exact h
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,← decompose x,map_sum,map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_smul,map_smul]
    suffices h : (projection C).mulVecLin (relations C i) = 0 by
      rw [mulVecLin_apply (relations C)ᵀ,mulVec_single_one]
      change x i • (projection C).mulVecLin (relations C i) = 0
      rw [h,smul_zero]
    by_cases e : i = root C i
    · by_cases hp : pin C i
      · rw [relations_eq,if_pos e,if_pos hp,
          projection_basis,column_pinned C hp]
      rw [relations_eq,if_pos e,if_neg hp,map_zero]
    rw [relations_eq,if_neg e,
      map_add,projection_basis,projection_basis,column_parent C e,neg_add_cancel]

variable [Fintype B]

theorem contained : LinearMap.ker (projection C).mulVecLin ≤ LinearMap.range Cᵀ.mulVecLin := by
  rw [kernel]
  rintro _ ⟨x,rfl⟩
  rw [← decompose x,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,mulVecLin_apply,mulVec_single_one]
  apply Submodule.smul_mem
  change relations C i ∈ LinearMap.range Cᵀ.mulVecLin
  rcases relations_row C i with e | ⟨b,e⟩
  · rw [e]
    exact Submodule.zero_mem _
  · refine ⟨Pi.single b 1,?_⟩
    rw [mulVecLin_apply,mulVec_single_one]
    exact e

end
end TorsionRealization.Compression.Forest
