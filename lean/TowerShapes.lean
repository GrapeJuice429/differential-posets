import TowerCorners
import TowerUyarDefs

/-!
# Colored Young diagrams and weighted edges

A shape is one Young diagram for each color. The rank is the total number
of boxes. Every edge of consecutive ranks has a unique color, and in that
color it adds precisely one outside corner.
-/

noncomputable section
namespace Critical.Young
open YoungDiagram
open scoped Classical

abbrev Shape (c : ℕ) := Fin c → YoungDiagram

variable {c n : ℕ}
variable {X Y Z : Shape c} {j l : Fin c}

def size (X : Shape c) : ℕ := ∑ j, (X j).cells.card

@[simp] theorem size_val (A : DiagramsAt c n) : size A.val = n := A.property

theorem card_le_size (X : Shape c) (j : Fin c) : (X j).cells.card ≤ size X :=
  Finset.single_le_sum (f := fun j => (X j).cells.card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

/-- Every diagram in a tuple of rank `n` is contained in the `n` by `n` square. -/
theorem in_square (A : DiagramsAt c n) (j : Fin c) :
    (A.val j).cells ⊆ Finset.range n ×ˢ Finset.range n := by
  rintro ⟨a,b⟩ h
  have hb := (card_le_size A.val j).trans_eq A.property
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr ((mem_iff_lt_colLen.mp h).trans_le ((clen_bound _ _).trans hb)),
     Finset.mem_range.mpr ((mem_iff_lt_rowLen.mp h).trans_le ((rlen_bound _ _).trans hb))⟩

instance instDiagramsFintype (c n : ℕ) : Fintype (DiagramsAt c n) := by
  let f (A : DiagramsAt c n) (j : Fin c) : ↥(Finset.range n ×ˢ Finset.range n).powerset :=
    ⟨(A.val j).cells, Finset.mem_powerset.mpr (in_square A j)⟩
  exact Fintype.ofInjective f fun A B h =>
    Subtype.ext (funext fun j => YoungDiagram.ext (congrArg Subtype.val (congrFun h j)))

def ranks (c n : ℕ) := Fintype.card (DiagramsAt c n)

@[simp] theorem ranks_zero (c : ℕ) : ranks c 0 = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨Gaetz.emptyTuple c, Gaetz.empty_unique⟩

@[simp] theorem ranks_one (c : ℕ) : ranks c 1 = c := by
  let e := Equiv.ofBijective Gaetz.coloredBox (Gaetz.coloredBox_bijective c)
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin c)

theorem size_mono (h : X ≤ Y) : size X ≤ size Y :=
  Finset.sum_le_sum fun j _ => Finset.card_le_card (cells_subset_iff.mpr (h j))

theorem size_lt (h : X < Y) : size X < size Y := by
  obtain ⟨j,hj⟩ : ∃ j, X j ≠ Y j := Function.ne_iff.mp h.ne
  exact Finset.sum_lt_sum (fun j _ => Finset.card_le_card (cells_subset_iff.mpr (h.le j)))
    ⟨j,Finset.mem_univ _,Finset.card_lt_card
      (cells_ssubset_iff.mpr (lt_of_le_of_ne (h.le j) hj))⟩

theorem eq_of_le_size (h : X ≤ Y) (hs : size Y ≤ size X) : X = Y :=
  eq_of_le_of_not_lt h fun hlt => (size_lt hlt).not_ge hs

theorem size_sup_inf (X Y : Shape c) : size (X ⊔ Y) + size (X ⊓ Y) = size X + size Y := by
  simp only [size, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.card_union_add_card_inter _ _

theorem size_change (h : ∀ l, l ≠ j → X l = Y l) :
    size X + (Y j).cells.card = size Y + (X j).cells.card := by
  have eq : (∑ l ∈ Finset.univ.erase j, (X l).cells.card) =
      ∑ l ∈ Finset.univ.erase j, (Y l).cells.card :=
    Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_erase.mp hl).1]
  have a := Finset.sum_erase_add Finset.univ (fun l => (X l).cells.card) (Finset.mem_univ j)
  have b := Finset.sum_erase_add Finset.univ (fun l => (Y l).cells.card) (Finset.mem_univ j)
  unfold size
  dsimp only at a b
  omega

def Edge (X Y : Shape c) (j : Fin c) : Prop :=
  (∀ l, l ≠ j → X l = Y l) ∧ X j ≤ Y j ∧ (Y j).cells.card = (X j).cells.card + 1

theorem Edge.le (h : Edge X Y j) : X ≤ Y := by
  intro l
  by_cases he : l = j
  · subst l; exact h.2.1
  · exact (h.1 l he).le

theorem Edge.size (h : Edge X Y j) : size Y = size X + 1 := by
  have := size_change h.1
  have := h.2.2
  omega

theorem Edge.ne (h : Edge X Y j) : X j ≠ Y j := by
  intro he
  have := h.2.2
  rw [he] at this
  omega

theorem Edge.unique (h : Edge X Y j) (h' : Edge X Y l) : j = l :=
  by_contra fun hn => h.ne (h'.1 _ hn)

theorem edge_of_change (h : X ≤ Y) (hs : size Y = size X + 1)
    (he : ∀ l, l ≠ j → X l = Y l) : Edge X Y j :=
  ⟨he,h j,by have := size_change he; omega⟩

theorem exists_edge (h : X ≤ Y) (hs : size Y = size X + 1) : ∃ j, Edge X Y j := by
  obtain ⟨j,hj⟩ : ∃ j, X j ≠ Y j := Function.ne_iff.mp (by
    intro he; rw [he] at hs; omega)
  let T := Function.update X j (Y j)
  have ht (l : Fin c) (hne : l ≠ j) : T l = X l := Function.update_of_ne hne _ _
  have hl : X ≤ T := by
    intro l
    by_cases he : l = j
    · subst l; simpa [T] using h j
    · exact (ht l he).symm.le
  have hu : T ≤ Y := by
    intro l
    by_cases he : l = j
    · subst l; simp [T]
    · rw [ht l he]; exact h l
  have hlt : size X < size T :=
    size_lt (lt_of_le_of_ne hl (fun he => hj ((congrFun he j).trans (Function.update_self _ _ _))))
  have eq : T = Y := eq_of_le_size hu (by omega)
  exact ⟨j, edge_of_change h hs fun l hne => (ht l hne).symm.trans (congrFun eq l)⟩

/-- Integer branching multiplicity. It is zero off the edges. -/
def weight (d : Fin c → ℕ) (X Y : Shape c) : ℤ :=
  ∑ j, if Edge X Y j then (d j : ℤ) else 0

theorem weight_edge (d : Fin c → ℕ) (h : Edge X Y j) : weight d X Y = d j := by
  unfold weight
  rw [Finset.sum_eq_single j]
  · exact if_pos h
  · exact fun l _ hne => if_neg (fun hl => hne (hl.unique h))
  · simp

theorem weight_zero (d : Fin c → ℕ) (h : ¬ X ≤ Y) : weight d X Y = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun he => h he.le

theorem weight_nonneg (d : Fin c → ℕ) (X Y : Shape c) : 0 ≤ weight d X Y :=
  Finset.sum_nonneg fun j _ => by split <;> omega

theorem weight_sq (d : Fin c → ℕ) (X Y : Shape c) :
    weight d X Y * weight d X Y = ∑ j, if Edge X Y j then (d j : ℤ)^2 else 0 := by
  by_cases h : ∃ j, Edge X Y j
  · obtain ⟨j,hj⟩ := h
    rw [weight_edge d hj, Finset.sum_eq_single j]
    · rw [if_pos hj, pow_two]
    · exact fun l _ hne => if_neg (fun hl => hne (hl.unique hj))
    · simp
  · push_neg at h
    simp [weight, h]

theorem weight_cast (d : Fin c → ℕ) (A : DiagramsAt c n) (B : DiagramsAt c (n+1)) :
    (weight d A.val B.val : ℂ) = diagramEdges d A B := by
  simp [weight,Edge,diagramEdges]

end Critical.Young
