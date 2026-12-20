import SpecialLocalGrid

/-!
# The two special-star constructions

The ordinary case has no mixed four-point blocks. Each exceptional star
uses one such block per reserved negative pair and one block through the
apex per grid row in the positive class. The remaining negative vertices
are grouped into columns of size 2d. In both cases the blank vertices are
inserted by cyclic matchings.
-/
namespace TorsionRealization.Special
open Finset Design
open scoped Classical
noncomputable section

variable {d y u : ℕ} {V : Type} {S : Finset V} {c : V → Tag}

private lemma order_bound (hd : 8 ≤ d) (hy : 3*y = (d-1)*u) : 7*u ≤ 3*y :=
  hy.symm ▸ Nat.mul_le_mul_right u (show 7 ≤ d-1 by omega)

private lemma no_hits (f : Empty → Prop) : hits f = 0 :=
  hits.eq_zero.mpr (fun i => nomatch i)

private def plain (h : SixInput d y) : Side d Empty (Fin (3*y+1)) :=
  Side.ofDesign (fun i : Empty => nomatch i) (fun i : Empty => nomatch i)
    (fun i => nomatch i) (fun i => nomatch i) h.plain
    (fun x z ne => by simp [ne,together,no_hits])

private theorem ordinary (hd : 8 ≤ d) (hu : 4 ≤ u) (hy : 3*y = (d-1)*u) (h : SixInput d y)
    (size : S.card = 2*d*u+1) (hc : Counts y false S c) :
    ∃ F, Local d (2*d*u) S c F := by
  let P := plain h
  let O := Fin (2*u-1)
  have room : 2*u-1 ≤ 3*y+1 := by have := order_bound hd hy; omega
  let e := Equiv.refl (Fin (3*y+1))
  let D : Deal P P O := deal e e (Fin.castLE room) (Fin.castLE_injective room)
    (by rintro _ _ _ _ ⟨i,_⟩; exact nomatch i)
  have count (x) : through P.port x + through P.large x = delta false := by
    rw [show through P.large x = 0 from no_hits _]
    simp [through,no_hits,delta]
  let T : Plan d y u false Empty (Fin (3*y+1)) (Fin (3*y+1)) O := {
    pos := by simp [delta]
    neg := by simp [delta]
    out := by simp [delta,O]; omega
    top := fun _ => False
    tops := hits.eq_zero.mpr (fun _ => id)
    P := P
    Q := P
    left := fun x _ => count x
    apex := fun _ hx => hx.elim
    cover := fun _ hx => hx.elim
    right := count
    unique := fun _ _ i => nomatch i
    D := D
  }
  exact T.realize hd hu hy size hc

section Negative
variable {J : Type}

/-- The negative parts are the disjoint pairs and the disjoint columns. -/
private def part : Minus d y J → Fin (y+1) ⊕ Array.Col d J
  | .inl p => .inl p.1
  | .inr p => .inr (p.1,p.2.2)

private def pair (d : ℕ) (J : Type) (i : Fin (y+1)) : Finset (Minus d y J) :=
  {.inl (i,false),.inl (i,true)}

private def column (y : ℕ) (k : Array.Col d J) : Finset (Minus d y J) :=
  univ.image (fun r => .inr (k.1,r,k.2))

private lemma in_pair (z : Minus d y J) (i : Fin (y+1)) :
    z ∈ pair d J i ↔ part z = .inl i := by
  rcases z with ⟨j,_|_⟩|k <;> simp [part,pair]

private lemma in_column (z : Minus d y J) (k : Array.Col d J) :
    z ∈ column y k ↔ part z = .inr k := by
  rcases z with p|⟨j,r,c⟩ <;> simp [part,column,Prod.ext_iff,eq_comm]

private lemma column_size (k : Array.Col d J) : (column y k).card = 2*d := by
  have inj : Function.Injective (fun r => Sum.inr (k.1,r,k.2) : Fin (2*d) → Minus d y J) := by
    intro r s h; simpa using h
  rw [column,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

variable [Fintype J]

private lemma same_part (x z : Minus d y J) :
    together (column y) x z + together (pair d J) x z = if part x = part z then 1 else 0 := by
  let g (k) := part x = k ∧ part z = k
  have eq : together (column y) x z + together (pair d J) x z = hits g := by
    rw [hits.plus,add_comm]
    simp only [together,in_pair,in_column,g]
  rw [eq]
  split
  · next h =>
    exact hits.eq_one.mpr ⟨part z,⟨h,rfl⟩,fun _ hk => hk.2.symm⟩
  · next h =>
    exact hits.eq_zero.mpr fun _ hk => h (hk.1.trans hk.2.symm)

private def paired (h : Has d (negative d y J)) : Side d (Fin (y+1)) (Minus d y J) := by
  refine Side.ofDesign (pair d J) (column y)
    (fun _ => card_pair (by simp)) column_size h ?_
  intro x z _
  have eq : negative d y J x z ↔ part x ≠ part z := by
    cases x <;> cases z <;> simp [negative,part]
  rw [add_assoc,same_part,eq]
  by_cases he : part x = part z <;> simp [he]

private lemma paired_count (h : Has d (negative d y J)) (z : Minus d y J) :
    through (paired h).port z + through (paired h).large z = 1 := by
  change through (pair d J) z + through (column y) z = 1
  rw [add_comm,← together_self,← together_self,same_part,if_pos rfl]

end Negative

private theorem exceptional (hd : 8 ≤ d) (hu : 4 ≤ u) (hy : 3*y = (d-1)*u) (h : SixInput d y)
    (size : S.card = 2*d*u+1) (hc : Counts y true S c) :
    ∃ F, Local d (2*d*u) S c F := by
  obtain ⟨J,fin,hJ,hp⟩ := h.positive
  obtain ⟨K,fin',hK,hn⟩ := h.minus
  let P := Array.positive hd hp
  let Q := paired hn
  let X := Array.Site d y J
  let O := Fin (2*u-3)
  have room : 2*u-3 ≤ y-1 := by have := order_bound hd hy; omega
  let a (o : O) : Fin (3*y+2) := ⟨2*y+2+o.val,by omega⟩
  have inj : Function.Injective a := by
    intro o p e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  let D : Deal P Q O := deal (Cyclic.positive hJ) (Cyclic.negative hK) a inj (by
    rintro o x z he ⟨i,hx,hz⟩
    apply Cyclic.avoids hJ hK (a o) (by simp [a]) (by dsimp [a]; omega) i x z _ _ he
    · exact mem_insert.mp hx |>.imp_right mem_singleton.mp
    · exact mem_insert.mp hz |>.imp_right mem_singleton.mp)
  let T : Plan d y u true (Fin (y+1)) X (Minus d y K) O := {
    pos := by simpa only [Fintype.card_fin] using Fintype.card_congr (Cyclic.positive hJ)
    neg := by simpa only [Fintype.card_fin] using Fintype.card_congr (Cyclic.negative hK)
    out := by simp [delta,O]; omega
    top := fun x => x = none
    tops := hits.eq_one.mpr ⟨none,rfl,fun _ e => e⟩
    P := P
    Q := Q
    left := Array.normal hd hp
    apex := by rintro _ rfl; exact Array.special hd hp
    cover := by rintro _ rfl; exact ⟨0,Array.pivot hd hp 0⟩
    right := paired_count hn
    unique := fun _ z i j _ hi _ hj =>
      Sum.inl.inj (((in_pair z i).mp hi).symm.trans ((in_pair z j).mp hj))
    D := D
  }
  exact T.realize hd hu hy size hc

theorem construction : Construction := by
  intro d y u hd hu hy h V ex S c size counts
  cases ex with
  | false => exact ordinary hd hu hy h size counts
  | true => exact exceptional hd hu hy h size counts

end
end TorsionRealization.Special
