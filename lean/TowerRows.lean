import TowerSplit

/-! # Adding and removing one longest row of a Young diagram -/

noncomputable section
namespace Critical.Young.Rows
open YoungDiagram
open scoped Classical

def shift : ℕ × ℕ ↪ ℕ × ℕ where
  toFun z := (z.1+1,z.2)
  inj' := by rintro ⟨a,b⟩ ⟨i,j⟩ h; simpa using h

def pop (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage shift shift.injective.injOn
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ ⟨hi,hj⟩ h
    simp only [Finset.mem_coe,Finset.mem_preimage] at h ⊢
    exact μ.up_left_mem (Nat.succ_le_succ hi) hj h

@[simp] theorem mem_pop (μ : YoungDiagram) (i j : ℕ) : (i,j) ∈ pop μ ↔ (i+1,j) ∈ μ :=
  Finset.mem_preimage (f := shift) (s := μ.cells) (hf := shift.injective.injOn)

theorem width_pop (μ : YoungDiagram) : (pop μ).rowLen 0 ≤ μ.rowLen 0 := by
  apply le_of_not_gt
  intro h
  exact end_missing μ 0 (μ.up_left_mem (Nat.zero_le 1) le_rfl
    ((mem_pop _ _ _).mp (mem_iff_lt_rowLen.mpr h)))

variable {μ : YoungDiagram} {q : ℕ}

def push (μ : YoungDiagram) (q : ℕ) (h : μ.rowLen 0 ≤ q) : YoungDiagram where
  cells := ({0} ×ˢ Finset.range q) ∪ μ.cells.map shift
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ ⟨hi,hj⟩ hm
    change a ≤ i at hi
    change b ≤ j at hj
    simp only [Finset.mem_coe,Finset.mem_union,Finset.mem_product,Finset.mem_singleton,
      Finset.mem_range,Finset.mem_map] at hm ⊢
    rcases hm with ⟨rfl,hq⟩|⟨⟨s,t⟩,hst,he⟩
    · exact Or.inl ⟨Nat.eq_zero_of_le_zero hi,hj.trans_lt hq⟩
    change (s+1,t) = (i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    cases a with
    | zero =>
      exact Or.inl ⟨rfl,(mem_iff_lt_rowLen.mp
        (μ.up_left_mem (Nat.zero_le s) hj hst)).trans_le h⟩
    | succ a => exact Or.inr ⟨(a,b),μ.up_left_mem (Nat.le_of_succ_le_succ hi) hj hst,rfl⟩

theorem mem_push_zero (h : μ.rowLen 0 ≤ q) (j : ℕ) : (0,j) ∈ push μ q h ↔ j < q := by
  simp [push,Finset.mem_map,shift]

theorem mem_push_succ (h : μ.rowLen 0 ≤ q) (i j : ℕ) :
    (i+1,j) ∈ push μ q h ↔ (i,j) ∈ μ := by
  simp [push,Finset.mem_map,shift]

theorem width_push (h : μ.rowLen 0 ≤ q) : (push μ q h).rowLen 0 = q := by
  refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
  · intro hq
    exact (lt_irrefl q) ((mem_push_zero h _).mp (mem_iff_lt_rowLen.mpr hq))
  · intro hq
    exact end_missing _ _ ((mem_push_zero h _).mpr hq)

theorem card_push (h : μ.rowLen 0 ≤ q) : (push μ q h).cells.card = q + μ.cells.card := by
  have hd : Disjoint (({0} : Finset ℕ) ×ˢ Finset.range q) (μ.cells.map shift) := by
    rw [Finset.disjoint_left]
    intro z hz hm
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_map.mp hm
    simp [shift] at hz
  rw [push,Finset.card_union_of_disjoint hd,Finset.card_product,Finset.card_singleton,
    one_mul,Finset.card_range,Finset.card_map]

theorem pop_push (h : μ.rowLen 0 ≤ q) : pop (push μ q h) = μ := by
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  exact (mem_pop _ _ _).trans (mem_push_succ h _ _)

theorem push_pop (h : μ.rowLen 0 = q) :
    push (pop μ) q ((width_pop μ).trans h.le) = μ := by
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  cases i with
  | zero => exact (mem_push_zero _ _).trans (h ▸ mem_iff_lt_rowLen.symm)
  | succ i => exact (mem_push_succ _ _ _).trans (mem_pop _ _ _)

theorem card_pop (h : μ.rowLen 0 = q) : q + (pop μ).cells.card = μ.cells.card := by
  rw [← card_push ((width_pop μ).trans h.le),push_pop h]

end Critical.Young.Rows
