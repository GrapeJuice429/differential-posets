import SpecialLocalFrame

/-!
# Local incidence calculation

The rows are the two pure designs, the mixed rows (including opposite
pairs), and one row for all blank labels. Their incidences are counted
before passing to the ambient star.
-/
namespace TorsionRealization.Special
open Finset
open scoped Classical
noncomputable section

variable {X Y I O : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype O]
variable {d y u : ℕ} {ex : Bool} {P : Side d I X} {Q : Side d I Y}

structure Plan (d y u : ℕ) (ex : Bool) (I X Y O : Type)
    [Fintype I] [Fintype X] [Fintype Y] [Fintype O] where
  pos : Fintype.card X = 3*y+1+delta ex
  neg : Fintype.card Y = 3*y+1+delta ex
  out : Fintype.card O + 1 + 2*delta ex = 2*u
  top : X → Prop
  tops : hits top = delta ex
  P : Side d I X
  Q : Side d I Y
  left : ∀ x, ¬top x → through P.port x + through P.large x = delta ex
  apex : ∀ x, top x → through P.port x + through P.large x = y + delta ex
  cover : ∀ x, top x → ∃ i, x ∈ P.port i
  right : ∀ z, through Q.port z + through Q.large z = delta ex
  unique : UniqueCross P Q
  D : Deal P Q O

lemma delta_le (ex : Bool) : delta ex ≤ 1 := by cases ex <;> decide

abbrev Index (P : Side d I X) (Q : Side d I Y) :=
  P.Pure ⊕ Q.Pure ⊕ Blend P Q ⊕ Unit

abbrev Points (X Y O : Type) := X ⊕ Y ⊕ O

def Deal.rows (D : Deal P Q O) : Index P Q → Finset (Points X Y O)
  | .inl b => (P.block b).disjSum ∅
  | .inr (.inl b) => (∅ : Finset X).disjSum ((Q.block b).disjSum ∅)
  | .inr (.inr (.inl b)) => (L P Q b).disjSum ((R P Q b).disjSum (D.W b))
  | .inr (.inr (.inr _)) => (∅ : Finset X).disjSum ((∅ : Finset Y).disjSum univ)

private lemma count_rows (p : Index P Q → Prop) :
    hits p = hits (fun b => p (.inl b)) + (hits (fun b => p (.inr (.inl b))) +
      (hits (fun b => p (.inr (.inr (.inl b)))) +
        (if p (.inr (.inr (.inr ()))) then 1 else 0))) := by
  rw [hits.plus]
  congr 1
  rw [hits.plus]
  congr 1
  rw [hits.plus]
  congr 1

private lemma never {A : Type} [Fintype A] : hits (fun _ : A => False) = 0 :=
  hits.eq_zero.mpr fun _ => id

namespace Deal
variable (D : Deal P Q O)

lemma size (hd : 8 ≤ d) (ho : 1 < Fintype.card O) :
    ∀ b, 1 < (D.rows b).card := by
  rintro (b|b|b|_)
  · rw [rows,card_disjSum]
    rcases P.block_size b with h|h <;> omega
  · rw [rows,card_disjSum,card_disjSum]
    rcases Q.block_size b with h|h <;> omega
  · rw [rows,card_disjSum,card_disjSum]
    have := blend_size b
    omega
  · simpa [rows] using ho

lemma left_count (x : X) :
    through D.rows (.inl x) = through P.block x + through (L P Q) x := by
  unfold through
  rw [count_rows]
  simp [rows,never]

lemma right_count (z : Y) :
    through D.rows (.inr (.inl z)) = through Q.block z + through (R P Q) z := by
  unfold through
  rw [count_rows]
  simp [rows,never]

lemma blank_count (o : O) :
    through D.rows (.inr (.inr o)) = Fintype.card X + 1 := by
  rw [← D.count o]
  unfold through
  rw [count_rows]
  simp [rows,never]

private lemma xx (x z : X) (ne : x ≠ z) :
    together D.rows (.inl x) (.inl z) = 1 := by
  unfold together
  rw [count_rows]
  simp [rows,never]
  change together P.block x z + together (L P Q) x z = 1
  rw [blend_left x z ne,P.pure_unique x z ne]

private lemma yy (x z : Y) (ne : x ≠ z) :
    together D.rows (.inr (.inl x)) (.inr (.inl z)) = 1 := by
  unfold together
  rw [count_rows]
  simp [rows,never]
  change together Q.block x z + together (R P Q) x z = 1
  rw [blend_right x z ne,Q.pure_unique x z ne]

private lemma oo (o p : O) (ne : o ≠ p) :
    together D.rows (.inr (.inr o)) (.inr (.inr p)) = 1 := by
  unfold together
  rw [count_rows]
  simp [rows,never]
  exact D.separate o p ne

private lemma xy (h : UniqueCross P Q) (x : X) (z : Y) :
    together D.rows (.inl x) (.inr (.inl z)) = 1 := by
  unfold together
  rw [count_rows]
  simpa [rows,never] using blend_cross h x z

private lemma xo (x : X) (o : O) :
    together D.rows (.inl x) (.inr (.inr o)) = 1 := by
  unfold together
  rw [count_rows]
  simpa [rows,never] using D.left x o

private lemma yo (z : Y) (o : O) :
    together D.rows (.inr (.inl z)) (.inr (.inr o)) = 1 := by
  unfold together
  rw [count_rows]
  simpa [rows,never] using D.right z o

lemma one (h : UniqueCross P Q) : ∀ v w, v ≠ w → together D.rows v w = 1 := by
  have rev (v w : Points X Y O) : together D.rows v w = together D.rows w v :=
    hits.congr fun _ => and_comm
  rintro (x|z|o) (x'|z'|o') ne
  · exact D.xx _ _ (fun e => ne (by rw [e]))
  · exact D.xy h _ _
  · exact D.xo _ _
  · rw [rev]; exact D.xy h _ _
  · exact D.yy _ _ (fun e => ne (by rw [e]))
  · exact D.yo _ _
  · rw [rev]; exact D.xo _ _
  · rw [rev]; exact D.yo _ _
  · exact D.oo _ _ (fun e => ne (by rw [e]))

end Deal


namespace Plan
variable (T : Plan d y u ex I X Y O)

def tag : Points X Y O → Tag
  | .inl x => if T.top x then .apex else .pos
  | .inr (.inl _) => .neg
  | .inr (.inr _) => .blank

lemma edge_left (x : X) (hx : ¬ T.top x) (hd : 8 ≤ d) (hy : 3*y = (d-1)*u) :
    2 * through T.D.rows (.inl x) = 2*d*u+2 := by
  obtain ⟨t,ht,he⟩ := blend_left_count T.unique x
  rw [T.D.left_count, ht, ← add_assoc]
  rw [T.neg,← T.pos] at he
  exact T.P.edge hd hy T.pos x t he (T.left x hx)

lemma edge_right (z : Y) (hd : 8 ≤ d) (hy : 3*y = (d-1)*u) :
    2 * through T.D.rows (.inr (.inl z)) = 2*d*u+2 := by
  obtain ⟨t,ht,he⟩ := blend_right_count T.unique z
  rw [T.D.right_count, ht, ← add_assoc]
  rw [T.pos,← T.neg] at he
  exact T.Q.edge hd hy T.neg z t he (T.right z)

lemma three (x : X) (hx : T.top x) (hd : 8 ≤ d) (hy : 3*y = (d-1)*u) :
    3 * through T.D.rows (.inl x) = 2*d*u+3 := by
  obtain ⟨t,ht,he⟩ := blend_left_count T.unique x
  rw [T.D.left_count, ht, ← add_assoc]
  rw [T.neg,← T.pos] at he
  exact T.P.three hd hy T.pos x t he (T.apex x hx)

lemma low (o : O) (hd : 8 ≤ d) (hu : 4 ≤ u) (hy : 3*y = (d-1)*u) :
    2 * through T.D.rows (.inr (.inr o)) < 2*d*u+2 := by
  rw [T.D.blank_count,T.pos,twice hd hy]
  have := delta_le ex
  omega

variable {A : Type} [AddCommGroup A]

@[simp] lemma pos_weight (a : A) (x : X) : weight a (T.tag (.inl x)) = a := by
  simp only [tag]; split <;> rfl

lemma zero_blend (a : A) (b : Blend T.P T.Q) :
    (∑ v ∈ T.D.rows (.inr (.inr (.inl b))), weight a (T.tag v)) = 0 := by
  rw [Deal.rows,sum_disjSum,sum_disjSum]
  simp only [T.pos_weight,show ∀ z : Y, weight a (T.tag (.inr (.inl z))) = -a from fun _ => rfl,
    show ∀ o : O, weight a (T.tag (.inr (.inr o))) = 0 from fun _ => rfl]
  simp [(blend_size b).2]

lemma valid (a : A) (ha : d • a = 0) :
    ∀ b, (∑ v ∈ T.D.rows b, weight a (T.tag v)) = 0 := by
  have hb : (2*d) • a = 0 := by rw [mul_smul,ha,smul_zero]
  rintro (b|b|b|_)
  · rw [Deal.rows,sum_disjSum,sum_empty,add_zero]
    simp only [T.pos_weight,sum_const]
    rcases T.P.block_size b with h|h <;> simp [h,ha,hb]
  · rw [Deal.rows,sum_disjSum,sum_disjSum,sum_empty,sum_empty,zero_add,add_zero]
    change (∑ _ ∈ T.Q.block b, -a) = 0
    rcases T.Q.block_size b with h|h <;> simp [h,ha,hb]
  · exact T.zero_blend a b
  · rw [Deal.rows,sum_disjSum,sum_disjSum,sum_empty,sum_empty,zero_add,zero_add]
    exact sum_const_zero

lemma force (f : Points X Y O → A) (a : A)
    (hf : ∀ b, (∑ v ∈ T.D.rows b, f v) = 0)
    (hn : ∀ v, T.tag v ≠ .apex → f v = weight a (T.tag v)) :
    ∀ v, f v = weight a (T.tag v) := by
  intro v
  by_cases hv : T.tag v = .apex
  · rcases v with x|z|o
    · have hx : T.top x := by simpa [tag] using hv
      obtain ⟨i,hi⟩ := T.cover x hx
      let b : Index T.P T.Q := .inr (.inr (.inl (.inl i)))
      have mem : Sum.inl x ∈ T.D.rows b := inl_mem_disjSum.mpr hi
      have htop : ∀ v, T.tag v = .apex → v = .inl x := by
        rintro (w|z|o) h
        · exact congrArg Sum.inl (hits_atMostOne (T.tops.trans_le (delta_le ex))
            (show T.top w by simpa [tag] using h) hx)
        · cases h
        · cases h
      have all : (∑ w ∈ (T.D.rows b).erase (.inl x), f w) =
          ∑ w ∈ (T.D.rows b).erase (.inl x), weight a (T.tag w) :=
        sum_congr rfl fun w hw => hn _ (fun hw' => (mem_erase.mp hw).1 (htop _ hw'))
      have eq : (∑ v ∈ T.D.rows b, f v) = ∑ v ∈ T.D.rows b, weight a (T.tag v) :=
        (hf _).trans (T.zero_blend a (.inl i)).symm
      rw [← add_sum_erase _ _ mem,← add_sum_erase _ (fun v => weight a (T.tag v)) mem,all] at eq
      exact add_right_cancel eq
    · cases hv
    · cases hv
  exact hn v hv


lemma model (hd : 8 ≤ d) (hu : 4 ≤ u) (hy : 3*y = (d-1)*u) :
    ∃ F, Local d (2*d*u) univ T.tag F := by
  have room : 1 < Fintype.card O := by
    have := T.out; have := delta_le ex; omega
  refine from_rows T.D.rows T.tag (T.D.size hd room) (T.D.one T.unique)
    ?_ ?_ ?_ T.valid T.force
  · rintro (x|z|o) h
    · exact T.edge_left x (by intro hx; simp [tag,hx] at h) hd hy
    · exact T.edge_right z hd hy
    · simp [tag] at h
  · rintro (x|z|o) h
    · by_cases hx : T.top x <;> simp [tag,hx] at h
    · cases h
    · exact T.low o hd hu hy
  · rintro (x|z|o) h
    · exact T.three x (by simpa [tag] using h) hd hy
    · cases h
    · cases h

lemma tag_count (k : Tag) :
    hits (fun v => T.tag v = k) =
      hits (fun x : X => T.tag (.inl x) = k) +
      (hits (fun _ : Y => Tag.neg = k) + hits (fun _ : O => Tag.blank = k)) := by
  rw [hits.plus]
  congr 1
  rw [hits.plus]
  rfl

include T in
theorem realize (hd : 8 ≤ d) (hu : 4 ≤ u) (hy : 3*y = (d-1)*u)
    {V : Type} {S : Finset V} {c : V → Tag}
    (size : S.card = 2*d*u+1) (counts : Counts y ex S c) :
    ∃ F, Local d (2*d*u) S c F := by
  apply transfer (tag := T.tag) _ _ (T.model hd hu hy)
  · rw [size,twice hd hy]
    simp only [Points,Fintype.card_sum,T.pos,T.neg]
    have := T.out
    omega
  · intro k h
    rw [T.tag_count]
    cases k with
    | blank => exact (h rfl).elim
    | pos =>
      rw [counts.pos]
      have e : hits (fun x => ¬T.top x) = 3*y+1 := by
        have htot := hits_complement T.top
        rw [T.tops,T.pos] at htot
        omega
      simpa [tag,never] using e
    | neg =>
      rw [counts.neg]
      have notNeg : hits (fun x => T.tag (.inl x) = .neg) = 0 :=
        hits.eq_zero.mpr fun x => by by_cases hx : T.top x <;> simp [tag,hx]
      rw [notNeg]
      simpa [never,hits.all,delta] using T.neg
    | apex =>
      rw [counts.apex]
      simpa [tag,never,delta] using T.tops

end Plan
end
end TorsionRealization.Special
