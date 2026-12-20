import DesignSixRows

/-!
# Restoring rows with one new point

The first spare point is adjacent to every cell. Adjoin a second spare
point together with each whole row. The only missing pairs are then the
two spare points and the pairs within each column.
-/
namespace TorsionRealization.Design.Six
open Function Finset
open scoped Classical
noncomputable section

variable {U W C : Type} (k : U → W) {d : ℕ}

def first (U C : Type) : Unit ⊕ U × C ↪ Bool ⊕ U × C where
  toFun := Sum.map (fun _ => false) id
  inj' := by rintro (a|a) (b|b) h <;> simp_all

def free (p q : U × C) := p ≠ q ∧ ¬cross k p q

lemma free_iff (p q : U × C) : free k p q ↔ p.1 ≠ q.1 ∧ column k p ≠ column k q := by
  unfold free cross
  by_cases h : p=q
  · simp [h]
  simp [h]

lemma first_iff (x y : Bool ⊕ U × C) :
    along (first U C) (cap Unit (free k)) x y ↔ match x,y with
    | .inl _,.inl _ => False
    | .inl b,.inr _ => b = false
    | .inr _,.inl b => b = false
    | .inr p,.inr q => p.1 ≠ q.1 ∧ column k p ≠ column k q := by
  rcases x with x|x <;> rcases y with y|y <;>
    simp [along,first,Sum.exists,cap.eq_1,cap.eq_2,cap.eq_3,free_iff,eq_comm]

variable [Fintype C]
def strip (C : Type) [Fintype C] (i : U) : Finset (Bool ⊕ U × C) :=
  insert (.inl true) (univ.image fun c => .inr (i,c))

lemma strip_size (i : U) (hc : Fintype.card C + 1 = d) : (strip C i).card = d := by
  have hi : Injective (fun c : C => (Sum.inr (i,c) : Bool ⊕ U × C)) :=
    fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2
  rw [strip,card_insert_of_notMem (by simp),card_image_of_injective _ hi,card_univ,hc]

@[simp] lemma strip_extra (i : U) (b : Bool) : Sum.inl b ∈ strip C i ↔ b = true := by
  simp [strip]

@[simp] lemma strip_cell (i : U) (p : U × C) : Sum.inr p ∈ strip C i ↔ i = p.1 := by
  rcases p with ⟨j,c⟩
  simp [strip]

def event (i : U) (p q : Bool ⊕ U × C) := p ≠ q ∧ p ∈ strip C i ∧ q ∈ strip C i

lemma event_iff (p q : Bool ⊕ U × C) :
    (∃ i : U, event i p q) ↔ match p,q with
    | .inl _,.inl _ => False
    | .inl b,.inr _ => b = true
    | .inr _,.inl b => b = true
    | .inr a,.inr b => a ≠ b ∧ a.1 = b.1 := by
  rcases p with p|p <;> rcases q with q|q <;> simp [event]
  aesop

theorem restore [Fintype U] (hc : Fintype.card C + 1 = d)
    (h : Has d (cap Unit (free k (C := C)))) :
    Has d (cap Bool (fun p q : U × C => column k p ≠ column k q)) := by
  have r : Has d (fun p q : Bool ⊕ U × C => ∃ i : U, event i p q) := by
    apply Has.collect (U := event) (fun i => Has.single _ (strip_size i hc))
    rintro i j (p|p) (q|q) hp hq <;> simp only [event,ne_eq,Sum.inl.injEq,
      strip_extra,strip_cell] at hp hq
    · exact (hp.1 (hp.2.1.trans hp.2.2.symm)).elim
    · exact hp.2.2.trans hq.2.2.symm
    · exact hp.2.1.trans hq.2.1.symm
    · exact hp.2.1.trans hq.2.1.symm
  refine ((h.embed (first U C)).join r ?_).mono_eq ?_
  · rintro (p|p) (q|q) a b <;> rw [first_iff] at a <;> rw [event_iff] at b <;>
      simp only at a b
    · simp_all
    · simp_all
    exact a.1 b.2
  · rintro (p|p) (q|q) <;> rw [first_iff,event_iff] <;> simp only [cap.eq_1,cap.eq_2,cap.eq_3]
    · simp
    · cases p <;> simp
    · cases q <;> simp
    · rcases p with ⟨i,c⟩
      rcases q with ⟨j,z⟩
      by_cases h : i=j <;> simp [h,column]

end
end TorsionRealization.Design.Six
