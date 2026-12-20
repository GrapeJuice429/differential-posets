import SpecialLocalSide

/-!
# The mixed blocks

A blank vertex is added to each pair of its perfect matching. All
opposite-sign pairs outside the four-point blocks are retained, whether
decorated or not. The four-point blocks receive no blank vertices.
-/
namespace TorsionRealization.Special
open Finset
open scoped Classical
noncomputable section

variable {X Y I O : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype O]
variable {d : ℕ} {P : Side d I X} {Q : Side d I Y}

structure Deal (P : Side d I X) (Q : Side d I Y) (O : Type) where
  M : O → X → Y → Prop
  perfect : ∀ o, Perfect (M o)
  good : ∀ o x z, M o x z → ¬shared P Q x z
  disjoint : ∀ o p x z, M o x z → M p x z → o = p

def deal {q : ℕ} [NeZero q] (e : X ≃ Fin q) (f : Y ≃ Fin q)
    (a : O → Fin q) (inj : Function.Injective a)
    (good : ∀ o x z, e x + a o = f z → ¬shared P Q x z) :
    Deal P Q O where
  M o x z := e x + a o = f z
  perfect := (disjoint_matchings e f a inj).1
  good := good
  disjoint := (disjoint_matchings e f a inj).2

def rest (P : Side d I X) (Q : Side d I Y) :=
  (univ : Finset (X × Y)).filter fun z => ¬shared P Q z.1 z.2

abbrev Blend (P : Side d I X) (Q : Side d I Y) := I ⊕ ↥(rest P Q)

def L (P : Side d I X) (Q : Side d I Y) : Blend P Q → Finset X
  | .inl i => P.port i
  | .inr j => {j.val.1}

def R (P : Side d I X) (Q : Side d I Y) : Blend P Q → Finset Y
  | .inl i => Q.port i
  | .inr j => {j.val.2}

def Deal.W (D : Deal P Q O) : Blend P Q → Finset O
  | .inl _ => ∅
  | .inr j => univ.filter fun o => D.M o j.val.1 j.val.2

lemma blend_size (b : Blend P Q) :
    0 < (L P Q b).card ∧ (L P Q b).card = (R P Q b).card := by
  cases b <;> simp [L,R,P.two,Q.two]

private lemma rest_row (P : Side d I X) (Q : Side d I Y)
    (x : X) (f : X → Y → Prop) :
    hits (fun j : rest P Q => x = j.val.1 ∧ f j.val.1 j.val.2) =
    hits (fun z => ¬shared P Q x z ∧ f x z) := by
  rw [hits.sub (rest P Q) (fun j => x = j.1 ∧ f j.1 j.2)]
  unfold rest
  rw [filter_filter,card_filter,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single x]
  · simp
  · intro w _ ne
    simp [Ne.symm ne]
  · simp

private lemma rest_col (P : Side d I X) (Q : Side d I Y)
    (z : Y) (f : X → Y → Prop) :
    hits (fun j : rest P Q => z = j.val.2 ∧ f j.val.1 j.val.2) =
    hits (fun x => ¬shared P Q x z ∧ f x z) := by
  rw [hits.sub (rest P Q) (fun j => z = j.2 ∧ f j.1 j.2)]
  unfold rest
  rw [filter_filter,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single z]
  · simp
  · intro w _ ne
    simp [Ne.symm ne]
  · simp

lemma blend_left (x z : X) (ne : x ≠ z) :
    together (L P Q) x z = together P.port x z := by
  unfold together
  rw [hits.plus, hits.eq_zero.mpr (show ∀ j : rest P Q, ¬(x ∈ L P Q (.inr j) ∧
      z ∈ L P Q (.inr j)) from by
    intro j h
    exact ne ((mem_singleton.mp h.1).trans (mem_singleton.mp h.2).symm)),add_zero]
  rfl

lemma blend_right (x z : Y) (ne : x ≠ z) :
    together (R P Q) x z = together Q.port x z := by
  unfold together
  rw [hits.plus, hits.eq_zero.mpr (show ∀ j : rest P Q, ¬(x ∈ R P Q (.inr j) ∧
      z ∈ R P Q (.inr j)) from by
    intro j h
    exact ne ((mem_singleton.mp h.1).trans (mem_singleton.mp h.2).symm)),add_zero]
  rfl

lemma blend_cross (h : UniqueCross P Q) (x : X) (z : Y) :
    hits (fun b => x ∈ L P Q b ∧ z ∈ R P Q b) = 1 := by
  rw [hits.plus]
  simp only [L,R,mem_singleton]
  rw [h.count, rest_row P Q x (fun _ w => z = w)]
  by_cases hz : shared P Q x z
  · rw [if_pos hz, hits.eq_zero.mpr,add_zero]
    rintro _ ⟨h,rfl⟩
    exact h hz
  · rw [if_neg hz,zero_add]
    exact hits.eq_one.mpr ⟨z, ⟨hz,rfl⟩, fun _ hw => hw.2.symm⟩


lemma hits_complement (f : X → Prop) :
    hits (fun x => ¬f x) + hits f = Fintype.card X := by
  unfold hits
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : X, 1 := sum_congr rfl fun x _ => by by_cases h : f x <;> simp [h]
    _ = _ := by simp

lemma blend_left_count (h : UniqueCross P Q) (x : X) :
    ∃ t, through (L P Q) x = through P.port x + t ∧
      t + 2*through P.port x = Fintype.card Y := by
  refine ⟨hits (fun z => ¬shared P Q x z),?_,?_⟩
  · unfold through
    rw [hits.plus]
    simpa only [L,mem_singleton,and_true] using congrArg (through P.port x + ·)
      (rest_row P Q x (fun _ _ => True))
  · rw [← h.row]
    exact hits_complement _

lemma blend_right_count (h : UniqueCross P Q) (z : Y) :
    ∃ t, through (R P Q) z = through Q.port z + t ∧
      t + 2*through Q.port z = Fintype.card X := by
  refine ⟨hits (fun x => ¬shared P Q x z),?_,?_⟩
  · unfold through
    rw [hits.plus]
    simpa only [R,mem_singleton,and_true] using congrArg (through Q.port z + ·)
      (rest_col P Q z (fun _ _ => True))
  · rw [← h.col]
    exact hits_complement _

namespace Deal
variable (D : Deal P Q O)

lemma left (x : X) (o : O) :
    hits (fun b => x ∈ L P Q b ∧ o ∈ D.W b) = 1 := by
  rw [hits.plus]
  simp only [L,W,mem_filter,mem_univ,true_and,mem_singleton,notMem_empty,and_false]
  rw [hits.eq_zero.mpr (fun _ => id),zero_add,rest_row P Q x (D.M o)]
  have e : hits (fun z => ¬shared P Q x z ∧ D.M o x z) = hits (D.M o x) :=
    hits.congr fun z => ⟨And.right, fun hz => ⟨D.good o x z hz,hz⟩⟩
  rw [e,(D.perfect o).row]

lemma right (z : Y) (o : O) :
    hits (fun b => z ∈ R P Q b ∧ o ∈ D.W b) = 1 := by
  rw [hits.plus]
  simp only [R,W,mem_filter,mem_univ,true_and,mem_singleton,notMem_empty,and_false]
  rw [hits.eq_zero.mpr (fun _ => id),zero_add,rest_col P Q z (D.M o)]
  have e : hits (fun x => ¬shared P Q x z ∧ D.M o x z) = hits (fun x => D.M o x z) :=
    hits.congr fun x => ⟨And.right, fun h => ⟨D.good o x z h,h⟩⟩
  rw [e,(D.perfect o).col]

lemma separate (o p : O) (ne : o ≠ p) : together D.W o p = 0 := by
  apply hits.eq_zero.mpr
  rintro (i|j) ⟨h,k⟩
  · exact notMem_empty o h
  · exact ne (D.disjoint _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp k).2)

/-- Each blank is added to exactly one pair at each positive vertex. -/
lemma count (o : O) : through D.W o = Fintype.card X := by
  unfold through
  rw [hits.plus]
  simp only [W,notMem_empty,mem_filter,mem_univ,true_and]
  rw [hits.eq_zero.mpr (fun _ => id),zero_add,
    hits.sub (rest P Q) (fun j => D.M o j.1 j.2)]
  unfold rest
  rw [filter_filter,card_filter,Fintype.sum_prod_type]
  calc
    _ = ∑ _ : X, 1 := by
      apply sum_congr rfl
      intro x _
      refine Eq.trans ?_ ((D.perfect o).row x)
      apply sum_congr rfl
      intro z _
      by_cases h : D.M o x z
      · simp [h,D.good o x z h]
      · simp [h]
    _ = _ := by simp

end Deal
end
end TorsionRealization.Special
