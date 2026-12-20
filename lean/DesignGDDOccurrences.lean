import DesignGDDSquare

/-!
# Labelled occurrences of pairs

The preliminary multidesign takes every `d`-subset of the group indices
with a fixed repetition count. For each pair, its occurrences are in
bijection with the product alphabet. Only the smaller index receives a
shift. The difference between the two shared coordinates records the
occurrence.
-/

noncomputable section
namespace TorsionRealization.Design.GDD
open Finset
open scoped Classical

variable {m d t : ℕ} {i j : Fin m} {A : Type}

abbrev Occurrence (m d t : ℕ) :=
  ↥((univ : Finset (Fin m)).powersetCard d) × Fin t

def support (o : Occurrence m d t) : Finset (Fin m) := o.1.val

theorem support_card (o : Occurrence m d t) : (support o).card = d :=
  (mem_powersetCard.mp o.1.property).2

abbrev PairOccurrences (d t : ℕ) (i j : Fin m) :=
  {o : Occurrence m d t // i ∈ support o ∧ j ∈ support o}

theorem pair_occurrences (hd : 2 ≤ d) (h : i ≠ j) (t : ℕ) :
    Fintype.card (PairOccurrences d t i j) = (m-2).choose (d-2) * t := by
  let s : Finset (Fin m) := {i,j}
  let Y := (univ \ s).powersetCard (d-2)
  have hs : s.card = 2 := by simp [s,h]
  have hsub : ∀ x : PairOccurrences d t i j, s ⊆ support x.val := by
    intro x u hu
    simp only [s,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact x.property.1
    · exact x.property.2
  have hdis : ∀ y : Y, Disjoint y.val s := by
    intro y
    apply disjoint_left.mpr
    exact fun _ hy => (mem_sdiff.mp ((mem_powersetCard.mp y.property).1 hy)).2
  let e : PairOccurrences d t i j ≃ Y × Fin t := {
    toFun := fun x => (⟨support x.val \ s,mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
        by rw [card_sdiff_of_subset (hsub x),support_card,hs]⟩⟩,x.val.2)
    invFun := fun y => ⟨(⟨y.1.val ∪ s,mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_union_of_disjoint (hdis y.1),(mem_powersetCard.mp y.1.property).2,hs]
      omega⟩⟩,y.2),by simp [support,s]⟩
    left_inv := fun x => Subtype.ext (Prod.ext (Subtype.ext
      (sdiff_union_of_subset (hsub x))) rfl)
    right_inv := fun y => Prod.ext (Subtype.ext (union_sdiff_cancel_right (hdis y.1))) rfl
  }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  unfold Y
  rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),Finset.card_fin,hs]

variable [Fintype A]

/-- Independent choices of bijections on the occurrence sets. -/
def labels (hd : 2 ≤ d) (hA : Fintype.card A = (m-2).choose (d-2) * t) (h : i ≠ j) :
    PairOccurrences d t i j ≃ A :=
  Fintype.equivOfCardEq ((pair_occurrences hd h t).trans hA.symm)

variable [AddCommGroup A]

def offset (hd : 2 ≤ d) (hA : Fintype.card A = (m-2).choose (d-2) * t)
    (o : Occurrence m d t) (i j : Fin m) : A :=
  if h : i < j ∧ i ∈ support o ∧ j ∈ support o then
    labels hd hA h.1.ne ⟨o,h.2⟩ else 0

theorem offset_difference (hd : 2 ≤ d) (hA : Fintype.card A = (m-2).choose (d-2) * t)
    (h : i < j) (o : Occurrence m d t) (ho : i ∈ support o ∧ j ∈ support o) :
    offset hd hA o i j - offset hd hA o j i = labels hd hA h.ne ⟨o,ho⟩ := by
  rw [offset,offset,dif_pos ⟨h,ho⟩,dif_neg (fun hh => h.not_gt hh.1),sub_zero]

theorem occurrence_of_difference (hd : 2 ≤ d)
    (hA : Fintype.card A = (m-2).choose (d-2) * t) (h : i < j) (a : A) :
    ∃! o : Occurrence m d t, i ∈ support o ∧ j ∈ support o ∧
      offset hd hA o i j - offset hd hA o j i = a := by
  obtain ⟨o,ho⟩ := (labels hd hA h.ne).surjective a
  refine ⟨o.val,⟨o.property.1,o.property.2,?_⟩,?_⟩
  · rw [offset_difference _ _ h _ o.property]
    exact ho
  · rintro u ⟨hi,hj,hu⟩
    rw [offset_difference _ _ h _ ⟨hi,hj⟩] at hu
    exact congrArg Subtype.val ((labels hd hA h.ne).injective (hu.trans ho.symm))

end TorsionRealization.Design.GDD
