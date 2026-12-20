import DesignSixGraft

/-!
# The negative graph of the six-point construction

The sparse missing graph is a disjoint union of grids until we put back
the reserved rows. The short columns are pairs, and the long columns
become the groups of 2d negative vertices in the paper.
-/
namespace TorsionRealization.Design.Six
open Function Finset
open scoped Classical
noncomputable section
variable {J : Type} {d x : ℕ}

abbrev Sheet (d : ℕ) (J : Type) := (J × Rows d) × Fin (d-1)

def key (d : ℕ) (J : Type) (p : J × Rows d) := (p.1,sectionOf d p.2)

lemma key_iff (v w : Sheet d J) :
    cross (key d J) v w ↔
      copies J (gaps d) (Equiv.prodAssoc J (Rows d) (Fin (d-1)) v)
        (Equiv.prodAssoc J (Rows d) (Fin (d-1)) w) := by
  rcases v with ⟨⟨i,r⟩,c⟩
  rcases w with ⟨⟨j,s⟩,t⟩
  by_cases e : i = j
  · subst j
    simp [cross,column,key,copies,gaps]
  simp [cross,column,key,copies,e]

def place (f : Unit ⊕ (J × Cell d) ≃ Fin (x+1)) :
    Bool ⊕ Sheet d J → Minus d x J
  | .inl b => .inl (f (.inl ()),b)
  | .inr ((j,.inl (r,b)),c) => .inl (f (.inr (j,r,c)),b)
  | .inr ((j,.inr r),c) => .inr (j,r,c)

def index (f : Unit ⊕ (J × Cell d) ≃ Fin (x+1)) :
    Bool ⊕ Sheet d J ≃ Minus d x J :=
  Equiv.ofBijective (place f) (by
    constructor
    · rintro (b|⟨⟨j,⟨r,b⟩|r⟩,c⟩) (a|⟨⟨k,⟨s,a⟩|s⟩,t⟩) h <;>
        simp [place,f.injective.eq_iff] at h ⊢ <;> tauto
    rintro (⟨i,b⟩|⟨j,r,c⟩)
    · obtain ⟨(_|⟨j,r,c⟩),rfl⟩ := f.surjective i
      · exact ⟨.inl b,rfl⟩
      exact ⟨.inr ((j,.inl (r,b)),c),rfl⟩
    exact ⟨.inr ((j,.inr r),c),rfl⟩)

lemma index_iff (f : Unit ⊕ (J × Cell d) ≃ Fin (x+1))
    (v w : Bool ⊕ Sheet d J) :
    cap Bool (fun p q => column (key d J) p ≠ column (key d J) q) v w ↔
      negative d x J (index f v) (index f w) := by
  change _ ↔ negative _ _ _ (place f v) (place f w)
  rcases v with b|⟨⟨j,⟨r,b⟩|r⟩,c⟩ <;>
    rcases w with a|⟨⟨k,⟨s,a⟩|s⟩,t⟩ <;>
    simp [cap,column,key,sectionOf,place,negative,f.injective.eq_iff,and_assoc]

theorem minus (hd : 3 ≤ d) (h : FullCovered d (3*x) (gaps d)) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card (J × Cell d) = x ∧ Has d (negative d x J) := by
  obtain ⟨V,J,_,_,e,hv,hj,h⟩ := h
  have mass : Fintype.card (J × Cell d) = x := by
    rw [patch_size,mul_left_comm, ← Fintype.card_prod] at hj
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hj
  have cs : Fintype.card (Sheet d J) = 3*x :=
    (Fintype.card_congr (Equiv.prodAssoc J (Rows d) (Fin (d-1)))).trans
      ((Fintype.card_prod _ _).trans hj)
  let i : Sheet d J ↪ Sheet d J := .refl _
  have z : Has d (puncture (i.trans (.inr : Sheet d J ↪ Unit ⊕ Sheet d J))
      (cross (key d J))) := by
    apply transfer_holes (reindex_holes (R := copies J (gaps d)) (e := e) h
      (Equiv.prodAssoc _ _ _) key_iff)
    rw [hv,Fintype.card_sum,Fintype.card_unit,cs,Nat.add_comm]
  rw [puncture_cap] at z
  have use : Has d (cap Unit (free (C := Fin (d-1)) (key d J))) := by
    have eq : puncture i (cross (key d J)) = free (key d J) := by
      funext v w
      apply propext
      refine and_congr Iff.rfl (not_congr ?_)
      exact ⟨by rintro ⟨a,b,rfl,rfl,k⟩; exact k, fun k => ⟨v,w,rfl,rfl,k⟩⟩
    rwa [eq] at z
  have c : Fintype.card (Fin (d-1)) + 1 = d := by rw [Fintype.card_fin]; omega
  let f : Unit ⊕ (J × Cell d) ≃ Fin (x+1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_unit,mass,Fintype.card_fin,
      Nat.add_comm])
  exact ⟨J,inferInstance,mass,(restore _ c use).transfer (index f) (index_iff f)⟩

end
end TorsionRealization.Design.Six
