import DesignFullField
import DesignProgression
import DesignSixDefs

/-!
# Removing copies of a fixed graph along an arithmetic progression

Only vertex-degree divisibility is needed of the missing graph. Replicating
it once for each edge of a d-clique supplies edge-count divisibility.
The number of copies then grows with the host size. All but one vertex
belong to the prescribed copies.
-/
namespace TorsionRealization.Design
open Function Finset
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype I] {d m g : ℕ} {R : I → I → Prop}

lemma ports_of_relation (sep : ∀ x y, R x y → x ≠ y) (sym : ∀ x y, R x y → R y x) :
    ∃ (E : Type) (_ : Fintype E) (u : Ports E I), u.Simple ∧ u.rel = R := by
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let E := {i : Pair I // R i.val.1 i.val.2}
  let u : Ports E I := fun e => Pair.ends _ e.val
  have hu : u.Simple :=
    ⟨fun e => (Pair.simple I).inj e.val,
      fun {e f x y} h a b c k => Subtype.ext
        ((Pair.simple I).unique (e := e.val) (f := f.val) h a b c k)⟩
  refine ⟨E,inferInstance,u,hu,?_⟩
  funext x y
  apply propext
  constructor
  · rintro ⟨hn,e,hx,hy⟩
    have a := (Pair.touches e.val x).mp hx
    have b := (Pair.touches e.val y).mp hy
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · exact (hn rfl).elim
    · exact e.property
    · exact sym _ _ e.property
    · exact (hn rfl).elim
  intro h
  have ne := sep _ _ h
  refine ⟨ne,?_⟩
  rcases ne.lt_or_gt with e|e
  · exact ⟨⟨⟨(x,y),e⟩,h⟩,⟨false,rfl⟩,⟨true,rfl⟩⟩
  exact ⟨⟨⟨(y,x),e⟩,sym _ _ h⟩,⟨true,rfl⟩,⟨false,rfl⟩⟩

lemma repeated_absorber (hd : 3 ≤ d) (sep : ∀ x y, R x y → x ≠ y)
    (sym : ∀ x y, R x y → R y x) (div : ∀ x, d-1 ∣ hits (R x)) :
    Nonempty (Absorber d (copies (Pair (Fin d)) R)) := by
  obtain ⟨s,rfl⟩ : ∃ s, d = s+2 := ⟨d-2,by omega⟩
  obtain ⟨E,_,u,hs,rfl⟩ := ports_of_relation sep sym
  apply replicated u hs
  intro x
  rw [Ports.degree_neighbors hs]
  exact div x

lemma FullCovered.flatten [Fintype J] (h : FullCovered d g (copies J R)) :
    FullCovered d g R := by
  obtain ⟨V,K,_,_,e,hv,hk,h⟩ := h
  have z := reindex_holes (e := e) (R := copies K (copies J R)) (S := copies (K × J) R)
    h (Equiv.prodAssoc K J I) (by
      rintro ⟨⟨i,j⟩,x⟩ ⟨⟨k,l⟩,y⟩
      change ((i,j) = (k,l) ∧ R x y) ↔ i=k ∧ j=l ∧ R x y
      simp [and_assoc])
  exact ⟨V,K × J,inferInstance,inferInstance,_,hv,
    by rw [Fintype.card_prod,mul_assoc,← Fintype.card_prod,hk],z⟩

lemma FullCovered.enlarge (h : FullCovered d g R)
    (gdd : GDD.Uniform d m g) : FullCovered d (m*g) R := by
  obtain ⟨V,J,_,_,e,hv,hj,h⟩ := h
  let U := J × I
  have hu : Fintype.card U = g := (Fintype.card_prod _ _).trans hj
  let f : U ↪ U := .refl _
  have a : Has d (puncture (f.trans (.inr : U ↪ Unit ⊕ U)) (copies J R)) :=
    transfer_holes (e := e) (R := copies J R) h _
      (by rw [Fintype.card_sum,hu,Fintype.card_unit,hv,Nat.add_comm])
  rw [puncture_cap] at a
  let K := Fin m
  have b := scale a (gdd.on (Fintype.card_fin m) hu)
  rw [puncture_blow,← puncture_cap] at b
  apply FullCovered.flatten (J := J)
  refine ⟨Unit ⊕ (K × U), K,inferInstance,inferInstance,_,?_,?_,b⟩
  · rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,hu,Nat.add_comm]
  rw [Fintype.card_fin,hu]

theorem full_progression [Nonempty I] (hd : 3 ≤ d) (sep : ∀ x y, R x y → x ≠ y)
    (sym : ∀ x y, R x y → R y x) (div : ∀ x, d-1 ∣ hits (R x)) :
    ∃ L : ℕ, 0 < L ∧ ∀ q : ℕ, 0 < q → L ∣ q → FullCovered d q R := by
  haveI : Nonempty (Pair (Fin d)) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩⟩
  obtain ⟨M,hm,gdd⟩ := gdd d hd
  obtain ⟨A⟩ := repeated_absorber hd sep sym div
  obtain ⟨g,hg,mg,c⟩ := field_full d hd A M hm
  refine ⟨d*g,Nat.mul_pos (by omega) hg,?_⟩
  intro q hq dv
  obtain ⟨m,hm,rfl⟩ := factor_groups hq dv
  exact c.flatten.enlarge (gdd m g hm hg mg)

end
end TorsionRealization.Design
