import DesignHoles

/-! # Scaling the complete, matching-deleted and rectangular cases -/
namespace TorsionRealization.Design
open Function Finset
open scoped Classical
noncomputable section
variable {d m k g y : ℕ}

lemma plain_cap {V : Type} (x y : Unit ⊕ V) :
    cap Unit (fun i j : V => i ≠ j) x y ↔ x ≠ y := by
  cases x <;> cases y <;> simp [cap]

theorem scale_plain (h : Has d (fun x y : Fin (g+1) => x ≠ y)) (gdd : GDD.Uniform d m g) :
    Has d (fun x y : Fin (m*g+1) => x ≠ y) := by
  let a : Fin (g+1) ≃ Unit ⊕ Fin g := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let b : Unit ⊕ Fin m × Fin g ≃ Fin (m*g+1) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  have h' := h.transfer (T := cap Unit (fun i j : Fin g => i ≠ j)) a
    fun x y => by rw [plain_cap]; exact a.injective.ne_iff.symm
  have p := scale h' (gdd.on (Fintype.card_fin m) (Fintype.card_fin g))
  apply p.transfer b
  intro x y
  rw [b.injective.ne_iff]
  rw [show blow (Fin m) (fun i j : Fin g => i ≠ j) = (fun x y => x ≠ y) from ?_]
  · exact plain_cap x y
  funext x y
  apply propext
  exact ⟨fun h e => h.elim (· (congrArg Prod.fst e)) (· (congrArg Prod.snd e)),
    fun h => or_iff_not_imp_left.mpr fun n e => h (Prod.ext (not_not.mp n) e)⟩

lemma pairs_cap {V : Type} (x y : Bool ⊕ V × Bool) :
    cap Bool (fun i j : V × Bool => i.1 ≠ j.1) x y ↔
      ((Equiv.sumProdDistrib Unit V Bool).symm (Sum.map (fun b => ((),b)) id x)).1 ≠
      ((Equiv.sumProdDistrib Unit V Bool).symm (Sum.map (fun b => ((),b)) id y)).1 := by
  rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩ <;>
    change _ ↔ (show Unit ⊕ V from _) ≠ _ <;> simp [cap, Equiv.sumProdDistrib]

def allPairs {V A : Type} (e : Unit ⊕ V ≃ A) : Bool ⊕ V × Bool ≃ A × Bool :=
  ((Equiv.sumCongr (Equiv.uniqueProd Bool Unit).symm (Equiv.refl _)).trans
    (Equiv.sumProdDistrib _ _ _).symm).trans (e.prodCongr (Equiv.refl _))

lemma allPairs_iff {V A : Type} (e : Unit ⊕ V ≃ A) (x y : Bool ⊕ V × Bool) :
    cap Bool (fun i j : V × Bool => i.1 ≠ j.1) x y ↔ (allPairs e x).1 ≠ (allPairs e y).1 := by
  rw [pairs_cap]
  exact e.injective.ne_iff.symm

theorem scale_pairs (h : Has d (fun x y : Fin (k+1) × Bool => x.1 ≠ y.1))
    (gdd : GDD.Uniform d m (k*2)) :
    Has d (fun x y : Fin (m*k+1) × Bool => x.1 ≠ y.1) := by
  let a : Unit ⊕ Fin k ≃ Fin (k+1) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let b : Unit ⊕ Fin m × Fin k ≃ Fin (m*k+1) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  have h' : Has d (cap Bool (fun i j : Fin k × Bool => i.1 ≠ j.1)) := by
    apply h.transfer (allPairs a).symm
    intro i j
    rw [allPairs_iff,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have p := scale h' (gdd.on (Fintype.card_fin m) (by simp : Fintype.card (Fin k × Bool) = k*2))
  let e := Equiv.sumCongr (Equiv.refl Bool) (Equiv.prodAssoc (Fin m) (Fin k) Bool).symm
  apply p.transfer (e.trans (allPairs b))
  intro x y
  rw [Equiv.trans_apply,Equiv.trans_apply,← allPairs_iff]
  rcases x with x|⟨i,j,x⟩ <;> rcases y with y|⟨a,b,y⟩ <;> try exact Iff.rfl
  change (i ≠ a ∨ j ≠ b) ↔ (i,j) ≠ (a,b)
  by_cases hi : i=a <;> simp [hi]

lemma scale_grids (h : HalfCovered d (2*y) (gridHoles d)) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card (J × Cell d) = y ∧
    Has d (fun x z => x ≠ z ∧ ¬ withheld d y J x z) := by
  obtain ⟨V,K,_,_,e,cv,ck,h⟩ := h
  let J := K × Pair (Fin d)
  have cj : Fintype.card (J × Cell d) = y := by
    rw [Fintype.card_congr (Equiv.prodAssoc _ _ _),Fintype.card_prod]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ck
  have scaled := reindex_holes (R := copies K (gridHoles d)) (e := e)
    (S := copies J Grid.hole) h (Equiv.prodAssoc _ _ _) (by
      rintro ⟨⟨i,j⟩,x⟩ ⟨⟨k,l⟩,z⟩
      change ((i,j) = (k,l) ∧ Grid.hole x z) ↔ i=k ∧ j=l ∧ Grid.hole x z
      simp [and_assoc])
  let f : J × Cell d ↪ Fin (y+1) ⊕ (J × Cell d) := .inr
  have p := transfer_holes scaled f (by rw [cv,Fintype.card_sum,Fintype.card_fin,cj]; omega)
  refine ⟨J,inferInstance,cj,p.mono_eq ?_⟩
  rintro (i|i) (j|j) <;> simp [puncture,withheld,along,f]

end
end TorsionRealization.Design
