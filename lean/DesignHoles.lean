import DesignScale

/-! # Transporting the holes and replicating whole designs -/
namespace TorsionRealization.Design
open Function Finset
open scoped Classical
noncomputable section
variable {V W U I J K : Type} {d m g : ℕ}

def puncture (e : I ↪ V) (R : I → I → Prop) (x y : V) :=
  x ≠ y ∧ ¬along e R x y

lemma split_over [Fintype V] [Fintype I] (e : I ↪ V) [Fintype W]
    (h : Fintype.card V = Fintype.card W + Fintype.card I) :
    ∃ f : W ⊕ I ≃ V, ∀ i, f (.inr i) = e i := by
  let k := Equiv.ofInjective e e.injective
  have size : Fintype.card W = Fintype.card {x // x ∉ Set.range e} := by
    rw [Fintype.card_subtype_compl,← Fintype.card_congr k,h,Nat.add_sub_cancel]
  let l := Fintype.equivOfCardEq size
  exact ⟨(Equiv.sumComm _ _).trans
    ((Equiv.sumCongr k l).trans (Equiv.sumCompl (· ∈ Set.range e))),fun _ => rfl⟩

theorem align [Fintype I] [Fintype V] [Fintype W]
    (e : I ↪ V) (f : I ↪ W) (h : Fintype.card V = Fintype.card W) :
    ∃ φ : V ≃ W, ∀ i, φ (e i) = f i := by
  let K := Fin (Fintype.card V - Fintype.card I)
  have le := Fintype.card_le_of_injective e e.injective
  have k : Fintype.card V = Fintype.card K + Fintype.card I := by
    rw [Fintype.card_fin,Nat.sub_add_cancel le]
  obtain ⟨p,hp⟩ := split_over e k
  obtain ⟨q,hq⟩ := split_over f (h.symm.trans k)
  refine ⟨p.symm.trans q,?_⟩
  intro i
  rw [← hp i,Equiv.trans_apply,Equiv.symm_apply_apply,hq]

lemma transfer_holes [Fintype I] [Fintype V] [Fintype W]
    {R : I → I → Prop} {e : I ↪ V} (h : Has d (puncture e R)) (f : I ↪ W)
    (hc : Fintype.card V = Fintype.card W) : Has d (puncture f R) := by
  obtain ⟨φ,hφ⟩ := align e f hc
  exact h.transfer φ fun x y => by simp only [puncture,along,Ne,← hφ,φ.injective.eq_iff]

lemma reindex_holes {R : I → I → Prop} {S : J → J → Prop}
    {e : I ↪ V} (h : Has d (puncture e R)) (φ : J ≃ I)
    (eq : ∀ i j, S i j ↔ R (φ i) (φ j)) : Has d (puncture (φ.toEmbedding.trans e) S) := by
  refine h.mono_eq ?_
  intro x y
  apply and_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨i,j,k,l,r⟩
    obtain ⟨i,rfl⟩ := φ.surjective i
    obtain ⟨j,rfl⟩ := φ.surjective j
    exact ⟨i,j,k,l,(eq _ _).mpr r⟩
  · rintro ⟨i,j,k,l,r⟩
    exact ⟨_,_,k,l,(eq i j).mp r⟩

lemma puncture_cap (e : I ↪ U) (R : I → I → Prop) :
    puncture (e.trans (.inr : U ↪ Unit ⊕ U)) R = cap Unit (puncture e R) := by
  funext x y
  rcases x with x|x <;> rcases y with y|y <;> simp [puncture,along,cap]

def batch (K : Type) (e : I ↪ U) : K × I ↪ K × U :=
  ⟨fun t => (t.1,e t.2),fun _ _ h => Prod.ext (Prod.mk.inj h).1
    (e.injective (Prod.mk.inj h).2)⟩

lemma puncture_blow (K : Type) (e : I ↪ U) (R : I → I → Prop) :
    blow K (puncture e R) = puncture (batch K e) (copies K R) := by
  funext ⟨i,x⟩ ⟨j,y⟩
  have aux : along (batch K e) (copies K R) (i,x) (j,y) ↔ i=j ∧ along e R x y := by
    constructor
    · rintro ⟨⟨m,a⟩,⟨n,b⟩,h,k,h',g⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
      exact ⟨h',a,b,rfl,rfl,g⟩
    rintro ⟨rfl,a,b,rfl,rfl,g⟩
    exact ⟨(i,a),(i,b),rfl,rfl,rfl,g⟩
  unfold blow puncture
  rw [aux]
  by_cases h : i=j <;> simp [h]

theorem scale_holes [Fintype I] {R : I → I → Prop} (h : HalfCovered d g R)
    (gdd : GDD.Uniform d m g) : HalfCovered d (m*g) R := by
  obtain ⟨V,J,_,_,e,hV,hJ,h⟩ := h
  let A := J × I
  let U := Fin (Fintype.card A) ⊕ A
  have hA : 2 * Fintype.card A = g := by rw [Fintype.card_prod,hJ]
  have hU : Fintype.card U = g := by rw [Fintype.card_sum,Fintype.card_fin,← two_mul,hA]
  let f : A ↪ U := .inr
  have a : Has d (puncture (f.trans (.inr : U ↪ Unit ⊕ U)) (copies J R)) :=
    transfer_holes (e := e) (R := copies J R) h _
      (by rw [Fintype.card_sum,hU,Fintype.card_unit,hV,Nat.add_comm])
  rw [puncture_cap] at a
  let K := Fin m
  have b := scale a (gdd.on (Fintype.card_fin m) hU)
  rw [puncture_blow,← puncture_cap] at b
  have c := reindex_holes (S := copies (K × J) R) b (Equiv.prodAssoc K J I)
    (by
      rintro ⟨⟨i,j⟩,x⟩ ⟨⟨k,l⟩,y⟩
      change ((i,j) = (k,l) ∧ R x y) ↔ i=k ∧ j=l ∧ R x y
      simp [and_assoc])
  refine ⟨Unit ⊕ (K × U),K × J,inferInstance,inferInstance,_,?_,?_,c⟩
  · rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,hU,Nat.add_comm]
  rw [Fintype.card_prod,Fintype.card_fin,← hJ]
  ring

end
end TorsionRealization.Design
