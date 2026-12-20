import DesignFullDefs
import DesignHoles

/-!
# Joining punctured designs of unequal sizes

All groups share a spare point. The global index for the missing copies
is the disjoint union of the local indices, which may vary by group.
-/

noncomputable section
namespace TorsionRealization.Design
open Function Finset
open scoped Classical

variable {K U I : Type} {d : ℕ}

private def includeFiber (c : U → K) (i : K) : Unit ⊕ {x // c x = i} ↪ Unit ⊕ U where
  toFun := Sum.map id Subtype.val
  inj' := by rintro (x|x) (y|y) h <;> simp_all [Subtype.ext_iff]

private lemma along_fiber (c : U → K) (i : K) (T : U → U → Prop) (x y : Unit ⊕ U) :
    along (includeFiber c i) (cap Unit (fun x y => T x.val y.val)) x y ↔
    match x,y with
    | .inl _,.inl _ => False
    | .inl _,.inr v => c v = i
    | .inr u,.inl _ => c u = i
    | .inr u,.inr v => c u = i ∧ c v = i ∧ T u v := by
  rcases x with x|x <;> rcases y with y|y <;>
    simp [along,includeFiber,cap.eq_1,cap.eq_2,cap.eq_3,Sum.exists,Subtype.exists]
  exact and_left_comm

private lemma join_fibers [Fintype K] (c : U → K) (T : U → U → Prop)
    (groups : ∀ i : K, Has d (cap Unit (fun x y : {u // c u = i} => T x.val y.val)))
    (across : Has d (fun x y => c x ≠ c y)) (ok : ∀ x y, c x ≠ c y → T x y) :
    Has d (cap Unit T) := by
  have sep : ∀ i j : K, ∀ x y, along (includeFiber c i)
      (cap Unit (fun x y => T x.val y.val)) x y → along (includeFiber c j)
      (cap Unit (fun x y => T x.val y.val)) x y → i = j := by
    rintro i j (x|x) (y|y) hi hj <;> rw [along_fiber] at hi hj <;> simp only at hi hj
    · exact hi.symm.trans hj
    · exact hi.symm.trans hj
    · exact hi.1.symm.trans hj.1
  have inside := Has.collect (fun i => (groups i).embed (includeFiber c i)) sep
  have outside (x y : Unit ⊕ U) :
      along Embedding.inr (fun x y => c x ≠ c y) x y ↔ match x,y with
      | .inr u,.inr v => c u ≠ c v
      | _,_ => False := by
    rcases x with x|x <;> rcases y with y|y <;> simp [along]
  apply (inside.join (across.embed Embedding.inr) ?_).mono_eq
  · rintro (x|x) (y|y) <;> simp only [outside,along_fiber,cap.eq_1,cap.eq_2,cap.eq_3]
    · simp
    · simp
    · simp
    · by_cases h : c x = c y
      · simp [h]
      · simp [h,ok x y h]
  · rintro (x|x) (y|y) ⟨i,hi⟩ ho <;> rw [outside] at ho <;>
      rw [along_fiber] at hi <;> simp only at ho hi
    exact ho (hi.1.trans hi.2.1.symm)

variable [Fintype I] {R : I → I → Prop}

theorem FullCovered.canonical {n : ℕ} (h : FullCovered d n R) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card (J × I) = n ∧
      Has d (cap Unit (fun x y => x ≠ y ∧ ¬copies J R x y)) := by
  obtain ⟨V,J,_,_,e,hv,hj,h⟩ := h
  have hj' : Fintype.card (J × I) = n := (Fintype.card_prod _ _).trans hj
  have t := transfer_holes (e := e) (R := copies J R) h
    ((Embedding.refl _).trans (.inr : J × I ↪ Unit ⊕ (J × I)))
    (by rw [Fintype.card_sum,Fintype.card_unit,hj',hv,Nat.add_comm])
  rw [puncture_cap] at t
  refine ⟨J,inferInstance,hj',?_⟩
  apply t.mono_eq
  rintro (x|x) (y|y) <;> simp [cap.eq_1,cap.eq_2,cap.eq_3,puncture,along]

theorem FullCovered.glue [Fintype U] [Fintype K] [DecidableEq K] (c : U → K)
    (groups : ∀ i : K, FullCovered d (Fintype.card {x // c x = i}) R)
    (across : Has d (fun x y => c x ≠ c y)) :
    FullCovered d (Fintype.card U) R := by
  choose J fin size h using fun i => (groups i).canonical
  letI := fin
  let e (i : K) : J i × I ≃ {x // c x = i} := Fintype.equivOfCardEq (size i)
  let f : (Σ i, J i) × I ≃ U :=
    (Equiv.sigmaProdDistrib J I).trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv c))
  have hf (i : K) (a : J i) (x : I) : f (⟨i,a⟩,x) = (e i (a,x)).val := rfl
  let T := puncture f.toEmbedding (copies (Σ i, J i) R)
  have local_design (i : K) : Has d (cap Unit (fun x y : {u // c u = i} => T x.val y.val)) := by
    apply (h i).transfer (Equiv.sumCongr (Equiv.refl Unit) (e i))
    rintro (x|⟨a,x⟩) (y|⟨b,y⟩) <;> simp only [Equiv.sumCongr_apply,Sum.map_inl,
      Sum.map_inr,cap.eq_1,cap.eq_2,cap.eq_3]
    unfold T puncture
    rw [← hf,← hf]
    change _ ↔ f _ ≠ f _ ∧ ¬along f.toEmbedding _ (f.toEmbedding _) (f.toEmbedding _)
    rw [along.apply,f.injective.ne_iff]
    simp [copies]
  have ok (x y) (hxy : c x ≠ c y) : T x y := by
    refine ⟨fun he => hxy (congrArg c he),?_⟩
    rintro ⟨⟨⟨i,a⟩,u⟩,⟨⟨j,b⟩,v⟩,rfl,rfl,he,_⟩
    obtain rfl : i = j := congrArg Sigma.fst he
    exact hxy ((e i (a,u)).property.trans (e i (b,v)).property.symm)
  have result := join_fibers c T local_design across ok
  unfold T at result
  rw [← puncture_cap] at result
  refine ⟨Unit ⊕ U,Σ i, J i,inferInstance,inferInstance,_,?_,?_,result⟩
  · rw [Fintype.card_sum,Fintype.card_unit,Nat.add_comm]
  · rw [← Fintype.card_prod]
    exact Fintype.card_congr f

end TorsionRealization.Design
