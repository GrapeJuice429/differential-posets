import SpecialLocalPlan

/-!
# The positive class with one exceptional point

The distinguished point is represented by `none`. Its mixed-block partners
are the left summand. On the remaining rectangular grids we reserve rows
through the distinguished point and columns that stay inside the grid.
-/
namespace TorsionRealization.Special.Array
open Finset Design
open scoped Classical
noncomputable section

variable {d y : ℕ} {J : Type} [Fintype J]

abbrev Core (d y : ℕ) (J : Type) := Fin (y+1) ⊕ (J × Cell d)
abbrev Site (d y : ℕ) (J : Type) := Option (Core d y J)
abbrev Row (d : ℕ) (J : Type) := J × Fin (2*d)
abbrev Col (d : ℕ) (J : Type) := J × Fin (d-1)

def cell (j : J) (r : Fin (2*d)) (c : Fin (d-1)) : Site d y J :=
  some (.inr (j,r,c))

def port (d : ℕ) (J : Type) (i : Fin (y+1)) : Finset (Site d y J) :=
  {none,some (.inl i)}

def row (y : ℕ) (p : Row d J) : Finset (Site d y J) :=
  insert none (univ.image (cell p.1 p.2))

def column (y : ℕ) (p : Col d J) : Finset (Site d y J) :=
  univ.image (fun r => cell p.1 r p.2)

omit [Fintype J] in
lemma port_size (i : Fin (y+1)) : (port d J i).card = 2 := card_pair (by simp)

omit [Fintype J] in
lemma row_size (hd : 8 ≤ d) (p : Row d J) : (row y p).card = d := by
  have h : Function.Injective (cell (y := y) p.1 p.2) := by
    intro a b hab; simpa [cell] using hab
  rw [row,card_insert_of_notMem,card_image_of_injective _ h,card_univ,Fintype.card_fin]
  · omega
  · simp [cell]

omit [Fintype J] in
lemma col_size (p : Col d J) : (column y p).card = 2*d := by
  have h : Function.Injective (fun r => cell (y := y) p.1 r p.2) := by
    intro a b hab; simpa [cell] using hab
  rw [column,card_image_of_injective _ h,card_univ,Fintype.card_fin]

omit [Fintype J] in
@[simp] lemma row_cell (p : Row d J) (j : J) (r : Fin (2*d)) (c : Fin (d-1)) :
    cell j r c ∈ row y p ↔ p = (j,r) := by
  simp [row,cell,Prod.ext_iff]

omit [Fintype J] in
@[simp] lemma col_cell (p : Col d J) (j : J) (r : Fin (2*d)) (c : Fin (d-1)) :
    cell j r c ∈ column y p ↔ p = (j,c) := by
  simp [column,cell,Prod.ext_iff]

omit [Fintype J] in
private lemma row_some (p : Row d J) (a : Core d y J) (ha : some a ∈ row y p) :
    ∃ c, a = .inr (p.1,p.2,c) := by
  obtain ⟨c,_,hc⟩ := mem_image.mp ((mem_insert.mp ha).resolve_left (by simp))
  exact ⟨c,(Option.some.inj hc).symm⟩

omit [Fintype J] in
private lemma row_exclusive (a : Core d y J) (p q : Row d J)
    (hp : some a ∈ row y p) (hq : some a ∈ row y q) : p = q := by
  obtain ⟨c,rfl⟩ := row_some p a hp
  exact ((row_cell q p.1 p.2 c).mp hq).symm

def event (y : ℕ) (p : Row d J) (x z : Site d y J) :=
  x ≠ z ∧ x ∈ row y p ∧ z ∈ row y p

def free (d y : ℕ) (J : Type) (x z : Core d y J) := x ≠ z ∧ ¬withheld d y J x z

def graph (d y : ℕ) (J : Type) (x z : Site d y J) :=
  along Function.Embedding.some (free d y J) x z ∨ ∃ p, event y p x z

theorem design (hd : 8 ≤ d) (h : Has d (free d y J)) : Has d (graph d y J) := by
  have rows : Has d (fun x z => ∃ p : Row d J, event y p x z) := by
    apply Has.collect (U := event (d := d) (J := J) y)
      (fun p => Has.single (row y p) (row_size hd p))
    intro p q x z hp hq
    cases x with
    | some a => exact row_exclusive a p q hp.2.1 hq.2.1
    | none =>
      cases z with
      | some a => exact row_exclusive a p q hp.2.2 hq.2.2
      | none => exact (hp.1 rfl).elim
  apply (h.embed Function.Embedding.some).join rows
  rintro _ _ ⟨a,b,rfl,rfl,hab,hfree⟩ ⟨p,_,ha,hb⟩
  obtain ⟨c,rfl⟩ := row_some p a ha
  obtain ⟨c',rfl⟩ := row_some p b hb
  exact hfree ⟨rfl,fun h => hab (by cases h; rfl),.inl rfl⟩


omit [Fintype J] in
private lemma off_col (p : Col d J) (i : Fin (y+1)) :
    some (.inl i) ∉ column y p := by simp [column,cell]

omit [Fintype J] in
private lemma off_row (p : Row d J) (i : Fin (y+1)) :
    some (.inl i) ∉ row y p := by simp [row,cell]

omit [Fintype J] in
private lemma no_top (p : Col d J) : none ∉ column y p := by simp [column,cell]

omit [Fintype J] in
private lemma has_top (p : Row d J) : none ∈ row y p := mem_insert_self _ _

omit [Fintype J] in
private lemma off_port (i : Fin (y+1)) (j : J) (r : Fin (2*d)) (c : Fin (d-1)) :
    cell j r c ∉ port d J i := by simp [cell,port]

omit [Fintype J] in
private lemma graph_flip (x z : Site d y J) : graph d y J x z ↔ graph d y J z x := by
  suffices h : ∀ x z, graph d y J x z → graph d y J z x from ⟨h x z,h z x⟩
  rintro a b (⟨v,w,rfl,rfl,ne,hw⟩|⟨p,ne,hp,hq⟩)
  · refine .inl ⟨w,v,rfl,rfl,ne.symm,?_⟩
    cases v <;> cases w <;> try exact id
    rintro ⟨j,h,hr⟩
    exact hw ⟨j.symm,h.symm,hr.imp Eq.symm Eq.symm⟩
  · exact .inr ⟨p,ne.symm,hq,hp⟩

private lemma pair_flip (x z : Site d y J) :
    ((if graph d y J x z then 1 else 0) + together (column y) x z +
        together (port d J) x z = 1) ↔
    ((if graph d y J z x then 1 else 0) + together (column y) z x +
        together (port d J) z x = 1) := by
  rw [show together (column y) x z = together (column y) z x from hits.congr fun _ => and_comm,
      show together (port d J) x z = together (port d J) z x from hits.congr fun _ => and_comm,
      graph_flip x z]

private lemma hits_no {A : Type} [Fintype A] : hits (fun _ : A => False) = 0 :=
  hits.eq_zero.mpr fun _ => id

private lemma hits_is {A : Type} [Fintype A] (a : A) : hits (fun z => z = a) = 1 :=
  hits.eq_one.mpr ⟨a,rfl,fun _ h => h⟩

private lemma cell_pair (j k : J) (r s : Fin (2*d)) (c t : Fin (d-1))
    (ne : cell (y := y) j r c ≠ cell k s t) :
    (if graph d y J (cell j r c) (cell k s t) then 1 else 0) +
      together (column y) (cell j r c) (cell k s t) +
      together (port (y := y) d J) (cell j r c) (cell k s t) = 1 := by
  have eq : along Function.Embedding.some (free d y J) (cell j r c) (cell k s t) ↔
      ¬(j = k ∧ (r = s ∨ c = t)) := by
    have n : (Sum.inr (j,r,c) : Core d y J) ≠ .inr (k,s,t) := fun h => ne (congrArg some h)
    rw [show along Function.Embedding.some (free d y J) (cell j r c) (cell k s t) ↔
        free d y J (.inr (j,r,c)) (.inr (k,s,t)) from along.apply _ _ _ _]
    by_cases hj : j = k
    · subst k
      have neq : (r,c) ≠ (s,t) := fun h => n (by rw [h])
      simp [free,n,withheld,copies,Grid.hole,neq]
    · simp [free,n,withheld,copies,hj]
  have rg : graph d y J (cell j r c) (cell k s t) ↔ (j,c) ≠ (k,t) := by
    simp only [graph,eq,event,ne,ne_eq,not_false_eq_true,row_cell,true_and,
      exists_eq_left,Prod.mk.injEq]
    by_cases hj : j = k
    · subst k
      by_cases hr : r = s
      · subst s
        have nc : c ≠ t := fun h => ne (by rw [h])
        simp [nc]
      · simp [hr]
    · simp [hj]
  rw [rg]
  simp only [together,off_port,and_self,hits_no,col_cell,add_zero]
  by_cases h : (j,c) = (k,t)
  · rw [h]
    simp [hits_is]
  · rw [if_pos h,hits.eq_zero.mpr,add_zero]
    rintro w ⟨hw,hv⟩
    exact h (hw.symm.trans hv)


private def exactPair (x z : Site d y J) :=
  (if graph d y J x z then 1 else 0) + together (column y) x z +
    together (port d J) x z = 1

private lemma top_pair (a : Core d y J) : exactPair none (some a) := by
  rcases a with i|⟨j,r,c⟩
  · have h : ¬graph d y J none (some (.inl i)) := by
      rintro (⟨_,_,h,_⟩|⟨p,_,_,hi⟩)
      · cases h
      · exact off_row p i hi
    have eq : together (port d J) none (some (.inl i)) = 1 := by
      exact hits.eq_one.mpr ⟨i,by simp [port],by
        intro k hk; simpa [port,eq_comm] using hk.2⟩
    rw [exactPair,if_neg h,eq]
    simp [together,no_top,hits_no]
  · change exactPair (y := y) none (cell j r c)
    have h : graph d y J none (cell j r c) := .inr ⟨(j,r),by simp [cell],
      has_top _,(row_cell _ _ _ _).mpr rfl⟩
    rw [exactPair,if_pos h]
    simp [together,no_top,off_port,hits_no]

private lemma ordinary_pair (i : Fin (y+1)) (a : Core d y J) (ne : .inl i ≠ a) :
    exactPair (some (.inl i)) (some a) := by
  have h : graph d y J (some (.inl i)) (some a) :=
    .inl ⟨.inl i,a,rfl,rfl,ne,by simp [withheld]⟩
  have eq : together (port d J) (some (.inl i)) (some a) = 0 := by
    apply hits.eq_zero.mpr
    rintro k ⟨hi,hk⟩
    have e : i = k := by simpa [port] using hi
    subst k
    exact ne (by simpa [port,eq_comm] using hk)
  rw [exactPair,if_pos h,eq]
  simp [together,off_col,hits_no]

private theorem exact_pairs (x z : Site d y J) (ne : x ≠ z) : exactPair x z := by
  cases x with
  | none =>
    cases z with
    | none => exact (ne rfl).elim
    | some a => exact top_pair a
  | some a =>
    cases z with
    | none => exact (pair_flip _ _).mpr (top_pair a)
    | some b =>
      have n : a ≠ b := fun h => ne (congrArg some h)
      rcases a with i|⟨j,r,c⟩
      · exact ordinary_pair i _ n
      rcases b with i|⟨k,s,t⟩
      · exact (pair_flip _ _).mpr (ordinary_pair i _ n.symm)
      exact cell_pair j k r s c t ne

def positive (hd : 8 ≤ d) (h : Has d (free d y J)) : Side d (Fin (y+1)) (Site d y J) :=
  Side.ofDesign (port d J) (column y) port_size col_size (design hd h) exact_pairs

variable (hd : 8 ≤ d) (h : Has d (free d y J))

lemma normal (x : Site d y J) (hx : ¬x = none) :
    through (positive hd h).port x + through (positive hd h).large x = 1 := by
  change through (port d J) x + through (column y) x = 1
  rcases x with _|⟨i|⟨j,r,c⟩⟩
  · exact (hx rfl).elim
  · have hi : through (port d J) (some (.inl i)) = 1 := by
      exact hits.eq_one.mpr ⟨i,by simp [port],by
        intro k hk; simpa [port,eq_comm] using hk⟩
    rw [hi]
    simp [through,off_col,hits_no]
  · change through (port (y := y) d J) (cell j r c) + through (column y) (cell j r c) = 1
    simp [through,off_port,col_cell,hits_no,hits_is]

lemma special :
    through (positive hd h).port none + through (positive hd h).large none = y+1 := by
  change through (port (y := y) d J) none + through (column (d := d) (J := J) y) none = y+1
  rw [show through (port (y := y) d J) none = Fintype.card (Fin (y+1)) from
    hits.all _ (fun _ => mem_insert_self _ _)]
  simp [through,no_top,hits_no]

lemma pivot (i : Fin (y+1)) : none ∈ (positive hd h).port i := mem_insert_self _ _

end
end TorsionRealization.Special.Array
