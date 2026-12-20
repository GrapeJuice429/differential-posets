import TowerRows

/-! # Counting colored partitions with a separate width bound in each color -/

noncomputable section
namespace Critical.Young
open YoungDiagram Rows
open scoped Classical

variable {c n q : ℕ} (h : Fin c → ℕ) (j : Fin c)

abbrev Bounded (n : ℕ) := {A : DiagramsAt c n // ∀ l, width A l ≤ h l}

def count (n : ℕ) : ℕ := Fintype.card (Bounded h n)

theorem count_stable (hlarge : ∀ j, n ≤ h j) : count h n = ranks c n := by
  let e : Bounded h n ≃ DiagramsAt c n :=
    { toFun := Subtype.val
      invFun := fun A => ⟨A,fun l => (width_le _ _).trans (hlarge l)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

theorem count_zero (c n : ℕ) : count (fun _ : Fin c => 0) n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · rw [if_pos hn,count_stable _ (by simp [hn]),hn,ranks_zero]
  rw [if_neg hn,count,Fintype.card_eq_zero_iff]
  refine ⟨fun A => hn ?_⟩
  rw [← A.val.property]
  apply Finset.sum_eq_zero
  intro l _
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ hab
  have he := mem_iff_lt_rowLen.mp ((A.val.val l).up_left_mem (Nat.zero_le a) le_rfl hab)
  exact (A.property l).not_gt (lt_of_le_of_lt (Nat.zero_le _) he)

def widen := Function.update h j (h j + 1)

@[simp] theorem widen_self : widen h j j = h j + 1 := Function.update_self _ _ _

theorem widen_other {k : Fin c} (hk : k ≠ j) : widen h j k = h k :=
  Function.update_of_ne hk _ _

theorem widen_le (k : Fin c) : h k ≤ widen h j k := by
  by_cases hk : k = j
  · rw [hk,widen_self]; omega
  rw [widen_other _ _ hk]

abbrev Old (n : ℕ) := {A : Bounded (widen h j) n // width A.val j ≤ h j}
abbrev New (n : ℕ) := {A : Bounded (widen h j) n // ¬width A.val j ≤ h j}

def oldEquiv (n : ℕ) : Old h j n ≃ Bounded h n where
  toFun A := ⟨A.val.val,fun k => by
    by_cases hk : k = j
    · rw [hk]; exact A.property
    exact (A.val.property k).trans_eq (widen_other _ _ hk)⟩
  invFun A := ⟨⟨A.val,fun k => (A.property k).trans (widen_le h j k)⟩,A.property j⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_split (n : ℕ) : count (widen h j) n = count h n + Fintype.card (New h j n) := by
  unfold count
  rw [← Fintype.card_congr (oldEquiv h j n),Fintype.card_subtype_compl]
  exact (Nat.add_sub_of_le (Fintype.card_subtype_le _)).symm

theorem new_width (A : New h j n) : width A.val.val j = h j + 1 := by
  have h₁ := A.val.property j
  rw [widen_self] at h₁
  exact le_antisymm h₁ (Nat.succ_le_of_lt (lt_of_not_ge A.property))

theorem new_empty (hn : n < h j + 1) : IsEmpty (New h j n) :=
  ⟨fun A => hn.not_ge ((new_width _ _ A).symm.trans_le (width_le _ _))⟩

def insertRow (he : n = q + (h j + 1)) (A : Bounded (widen h j) q) : New h j n := by
  let μ := A.val.val j
  have hw : μ.rowLen 0 ≤ h j+1 := (A.property j).trans_eq (widen_self _ _)
  let ν := push μ (h j+1) hw
  let B := Function.update A.val.val j ν
  have hs : size B = n := by
    have hsz := size_change (X := A.val.val) (Y := B) (j := j)
      (fun k hk => (Function.update_of_ne hk _ _).symm)
    rw [size_val,show B j = ν from Function.update_self _ _ _,card_push] at hsz
    unfold μ at hsz
    omega
  have hw' : width (⟨B,hs⟩ : DiagramsAt c n) j = h j+1 := by
    simp only [width,B,Function.update_self,ν,width_push]
  refine ⟨⟨⟨B,hs⟩,?_⟩,?_⟩
  · intro k
    by_cases hk : k = j
    · rw [hk,hw',widen_self]
    simpa only [width,B,Function.update_of_ne hk] using A.property k
  change ¬ width (⟨B,hs⟩ : DiagramsAt c n) j ≤ h j
  rw [hw']
  omega

def deleteRow (he : n = q + (h j + 1)) (A : New h j n) : Bounded (widen h j) q := by
  let μ := A.val.val.val j
  have hw : μ.rowLen 0 = h j+1 := new_width _ _ A
  let B := Function.update A.val.val.val j (pop μ)
  have hs : size B = q := by
    have hsz := size_change (X := A.val.val.val) (Y := B) (j := j)
      (fun k hk => (Function.update_of_ne hk _ _).symm)
    rw [size_val,show B j = pop μ from Function.update_self _ _ _] at hsz
    have hd := card_pop hw
    unfold μ at hsz hd
    omega
  refine ⟨⟨B,hs⟩,?_⟩
  intro k
  by_cases hk : k = j
  · subst k
    simp only [width,B,Function.update_self,widen_self]
    exact (width_pop _).trans hw.le
  simpa only [width,B,Function.update_of_ne hk] using A.val.property k

def newEquiv (he : n = q + (h j + 1)) : Bounded (widen h j) q ≃ New h j n where
  toFun := insertRow h j he
  invFun := deleteRow h j he
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      simp only [deleteRow,insertRow,Function.update_self,pop_push]
    simp only [deleteRow,insertRow,Function.update_of_ne hk]
  right_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      simp only [insertRow,deleteRow,Function.update_self]
      exact push_pop (new_width _ _ A)
    simp only [insertRow,deleteRow,Function.update_of_ne hk]

theorem count_widen (n : ℕ) :
    count (widen h j) n = count h n +
      if h j+1 ≤ n then count (widen h j) (n-(h j+1)) else 0 := by
  rw [count_split]
  split
  · rename_i he
    rw [← Fintype.card_congr (newEquiv h j (Nat.sub_add_cancel he).symm)]
    rfl
  · rename_i he
    rw [Fintype.card_eq_zero_iff.mpr (new_empty h j (lt_of_not_ge he))]

end Critical.Young
