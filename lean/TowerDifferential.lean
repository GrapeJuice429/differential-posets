import TowerShapes

/-!
# The differential identity for all integer-weighted Young products

On the diagonal the difference counts one extra outside corner per color.
Away from the diagonal the unique possible common successor is the union,
and the common predecessor is the intersection. Opposite edges in this
square have the same color.
-/

noncomputable section
namespace Critical.Young
open YoungDiagram
open scoped Classical
variable {c n : ℕ}

def parameter (d : Fin c → ℕ) : ℕ := ∑ j, d j ^ 2

theorem edge_insert (X : Shape c) (j : Fin c) (i : ℕ) (h : i ∈ addable (X j)) :
    Edge X (Function.update X j (addBox (X j) i h)) j := by
  refine ⟨fun l hl => (Function.update_of_ne hl _ _).symm, ?_⟩
  rw [Function.update_self]
  exact ⟨le_addBox h, addBox_size h⟩

theorem edge_remove (X : Shape c) (j : Fin c) (i : ℕ) (h : i ∈ removable (X j)) :
    Edge (Function.update X j (removeBox (X j) i h)) X j := by
  refine ⟨fun l hl => Function.update_of_ne hl _ _, ?_⟩
  rw [Function.update_self]
  exact ⟨removeBox_le h, (removeBox_size h).symm⟩

def insertAt (A : DiagramsAt c n) (j : Fin c) (i : ℕ) (h : i ∈ addable (A.val j)) :
    DiagramsAt c (n+1) :=
  ⟨_,(edge_insert A.val j i h).size.trans (congrArg Nat.succ A.property)⟩

def removeAt (B : DiagramsAt c (n+1)) (j : Fin c) (i : ℕ) (h : i ∈ removable (B.val j)) :
    DiagramsAt c n :=
  ⟨_,Nat.succ.inj ((edge_remove B.val j i h).size.symm.trans B.property)⟩

theorem upper_card (A : DiagramsAt c n) (j : Fin c) :
    (Finset.univ.filter (fun B : DiagramsAt c (n+1) => Edge A.val B.val j)).card =
      (addable (A.val j)).card := by
  symm
  refine Finset.card_bij (insertAt A j) (fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge_insert A.val j i hi⟩) ?_ ?_
  · intro i hi l hl h
    have e := congrArg (fun B : DiagramsAt c (n+1) => B.val j) h
    simp only [insertAt, Function.update_self] at e
    exact addBox_inj e
  · intro B hB
    have h := (Finset.mem_filter.mp hB).2
    obtain ⟨i,ha,_,he,_⟩ := corner_of_edge h.2.1 h.2.2
    refine ⟨i,ha,Subtype.ext (funext fun l => ?_)⟩
    by_cases hl : l = j
    · subst l; simpa only [insertAt, Function.update_self] using he
    · exact (Function.update_of_ne hl _ _).trans (h.1 l hl)

theorem lower_card (B : DiagramsAt c (n+1)) (j : Fin c) :
    (Finset.univ.filter (fun A : DiagramsAt c n => Edge A.val B.val j)).card =
      (removable (B.val j)).card := by
  symm
  refine Finset.card_bij (removeAt B j) (fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge_remove B.val j i hi⟩) ?_ ?_
  · intro i hi l hl h
    have e := congrArg (fun A : DiagramsAt c n => A.val j) h
    simp only [removeAt, Function.update_self] at e
    exact removeBox_inj e
  · intro A hA
    have h := (Finset.mem_filter.mp hA).2
    obtain ⟨i,_,hr,_,he⟩ := corner_of_edge h.2.1 h.2.2
    refine ⟨i,hr,Subtype.ext (funext fun l => ?_)⟩
    by_cases hl : l = j
    · subst l; simpa only [removeAt, Function.update_self] using he
    · exact (Function.update_of_ne hl _ _).trans (h.1 l hl).symm

variable (d : Fin c → ℕ)

def commonUp (A B : DiagramsAt c n) : ℤ :=
  ∑ T : DiagramsAt c (n+1), weight d A.val T.val * weight d B.val T.val

def commonDown (A B : DiagramsAt c (n+1)) : ℤ :=
  ∑ T : DiagramsAt c n, weight d T.val A.val * weight d T.val B.val

theorem up_diagonal (A : DiagramsAt c n) :
    commonUp d A A =
      (∑ j, ((removable (A.val j)).card : ℤ) * (d j : ℤ)^2) + parameter d := by
  unfold commonUp
  simp_rw [weight_sq]
  rw [Finset.sum_comm, parameter, Nat.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, Finset.sum_const, upper_card, addable_card,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_mul, one_mul]

theorem down_diagonal (A : DiagramsAt c (n+1)) :
    commonDown d A A =
      ∑ j, ((removable (A.val j)).card : ℤ) * (d j : ℤ)^2 := by
  unfold commonDown
  simp_rw [weight_sq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, Finset.sum_const, lower_card, nsmul_eq_mul]

theorem up_bottom (A B : DiagramsAt c 0) : commonUp d A B = parameter d := by
  rw [Gaetz.empty_unique A, Gaetz.empty_unique B, up_diagonal]
  suffices h : removable ⊥ = ∅ by simp [Gaetz.emptyTuple,h]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := rlen_bound ⊥ i
  rw [cells_bot, Finset.card_empty] at h
  exact (mem_removable.mp hi).not_ge ((Nat.zero_le _).trans' h)

theorem common_sup {A B : DiagramsAt c n} {T : DiagramsAt c (n+1)} (hne : A ≠ B)
    (ha : A.val ≤ T.val) (hb : B.val ≤ T.val) : A.val ⊔ B.val = T.val := by
  have hlt : size A.val < size (A.val ⊔ B.val) := by
    apply size_lt
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    exact hne (Subtype.ext (eq_of_le_size (sup_eq_left.mp he.symm) (by simp)).symm)
  apply eq_of_le_size (sup_le ha hb)
  rw [size_val] at hlt ⊢
  exact hlt

theorem common_inf {A B : DiagramsAt c (n+1)} {T : DiagramsAt c n} (hne : A ≠ B)
    (ha : T.val ≤ A.val) (hb : T.val ≤ B.val) : A.val ⊓ B.val = T.val := by
  have hlt : size (A.val ⊓ B.val) < size A.val := by
    apply size_lt
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    exact hne (Subtype.ext (eq_of_le_size (inf_eq_left.mp he) (by simp)))
  symm
  apply eq_of_le_size (le_inf ha hb)
  rw [size_val] at hlt ⊢
  exact Nat.le_of_lt_succ hlt

theorem opposite (A B : DiagramsAt c (n+1)) (hu : size (A.val ⊔ B.val) = n+2)
    (hl : size (A.val ⊓ B.val) = n) :
    weight d A.val (A.val ⊔ B.val) = weight d (A.val ⊓ B.val) B.val := by
  obtain ⟨j,hj⟩ := exists_edge (le_sup_left : A.val ≤ A.val ⊔ B.val) (by rw [hu, size_val])
  have h : Edge (A.val ⊓ B.val) B.val j := by
    refine edge_of_change inf_le_right (by rw [hl, size_val]) ?_
    intro l hne
    exact inf_eq_right.mpr (sup_eq_left.mp (hj.1 l hne).symm)
  rw [weight_edge d hj, weight_edge d h]

theorem off_diagonal {A B : DiagramsAt c (n+1)} (hne : A ≠ B) :
    commonUp d A B = commonDown d A B := by
  have hs := size_sup_inf A.val B.val
  rw [size_val, size_val] at hs
  have hup (T : DiagramsAt c (n+2)) (ht : A.val ⊔ B.val ≠ T.val) :
      weight d A.val T.val * weight d B.val T.val = 0 := by
    by_cases ha : A.val ≤ T.val
    · rw [weight_zero d (fun hb => ht (common_sup hne ha hb)), mul_zero]
    · rw [weight_zero d ha, zero_mul]
  have hlo (T : DiagramsAt c n) (ht : A.val ⊓ B.val ≠ T.val) :
      weight d T.val A.val * weight d T.val B.val = 0 := by
    by_cases ha : T.val ≤ A.val
    · rw [weight_zero d (fun hb => ht (common_inf hne ha hb)), mul_zero]
    · rw [weight_zero d ha, zero_mul]
  unfold commonUp commonDown
  by_cases hu : size (A.val ⊔ B.val) = n+2
  · have hl : size (A.val ⊓ B.val) = n := by omega
    let U : DiagramsAt c (n+2) := ⟨_,hu⟩
    let L : DiagramsAt c n := ⟨_,hl⟩
    rw [Finset.sum_eq_single U (fun T _ h => hup T (fun e => h (Subtype.ext e.symm))) (by simp),
        Finset.sum_eq_single L (fun T _ h => hlo T (fun e => h (Subtype.ext e.symm))) (by simp)]
    have ho := opposite d B A (by rw [sup_comm]; exact hu) (by rw [inf_comm]; exact hl)
    rw [sup_comm, inf_comm] at ho
    exact (congrArg₂ (· * ·) (opposite d A B hu hl) ho).trans (mul_comm _ _)
  · have hl : size (A.val ⊓ B.val) ≠ n := by omega
    rw [Finset.sum_eq_zero (fun T _ => hup T (fun e => hu ((congrArg size e).trans T.property))),
        Finset.sum_eq_zero (fun T _ => hlo T (fun e => hl ((congrArg size e).trans T.property)))]

/-- Entrywise differential relation, with the full weighted multiplicities. -/
theorem differential (A B : DiagramsAt c (n+1)) :
    commonUp d A B = commonDown d A B + if A = B then (parameter d : ℤ) else 0 := by
  by_cases h : A = B
  · subst B; rw [up_diagonal, down_diagonal, if_pos rfl]
  · rw [off_diagonal d h, if_neg h, add_zero]

end Critical.Young
