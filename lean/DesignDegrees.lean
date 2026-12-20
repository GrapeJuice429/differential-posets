import DesignExpansion

/-! # Divisibility of degrees under clique expansion -/
namespace TorsionRealization.Design
open Finset
open scoped Classical
noncomputable section
variable {V E I J : Type} {s : ℕ}

lemma hits_prod [Fintype I] [Fintype J] (p : I × J → Prop) :
    hits p = ∑ i, hits (fun j => p (i,j)) := Fintype.sum_prod_type _

lemma hits_off [Fintype I] (x : I) : hits (fun y => x ≠ y) = Fintype.card I - 1 := by
  rw [hits.congr (q := fun y => y ∈ univ.erase x) (by intro y; simp [ne_comm]),hits.member]
  simp

namespace Ports
variable {u : Ports E V} (h : u.Simple)

include h in
lemma two (i : E) : u i false ≠ u i true := (h.inj i).ne (by decide)

include h in
lemma count_ends [Fintype V] (i : E) : hits (u.atEdge i) = 2 := by
  rw [hits.congr (q := fun y => y ∈ ({u i false,u i true} : Finset V))
    (by intro y; simp [either,eq_comm]),hits.member,card_pair (two h i)]

include h in
lemma other_end (i : E) {x} (hx : u.atEdge i x) : ∃! y, x ≠ y ∧ u.atEdge i y := by
  have ne := two h i
  obtain ⟨b,rfl⟩ := hx
  cases b
  · refine ⟨u i true,⟨ne,u.ends i true⟩,?_⟩
    rintro _ ⟨n,⟨_|_,rfl⟩⟩ <;> first | contradiction | rfl
  · refine ⟨u i false,⟨ne.symm,u.ends i false⟩,?_⟩
    rintro _ ⟨n,⟨_|_,rfl⟩⟩ <;> first | contradiction | rfl

include h in
lemma degree_neighbors [Fintype E] [Fintype V] (x : V) :
    u.degree x = hits (u.rel x) := by
  let B (e : E) (y : V) := u.atEdge e x ∧ x ≠ y ∧ u.atEdge e y
  have hv (e : E) : hits (B e) = if u.atEdge e x then 1 else 0 := by
    split
    · rename_i hx
      rw [hits.congr (q := fun y => x ≠ y ∧ u.atEdge e y)
        (fun y => and_iff_right hx),hits.eq_one]
      exact other_end h e hx
    · rename_i hn
      exact hits.eq_zero.mpr fun _ p => hn p.1
  have he (y : V) : hits (fun e => B e y) = if u.rel x y then 1 else 0 := by
    split
    · rename_i k
      obtain ⟨ne,e,ex,ey⟩ := k
      exact hits.eq_one.mpr ⟨e,⟨ex,ne,ey⟩,fun _ t => h.unique ne t.1 t.2.2 ex ey⟩
    · rename_i hn
      exact hits.eq_zero.mpr fun i p => hn ⟨p.2.1,i,p.1,p.2.2⟩
  rw [degree_eq,← hits.eq_card]
  unfold hits
  simp_rw [← hv,← he]
  exact sum_comm

include h in
theorem degree_old [Fintype E] [Fintype V] (x : V) :
    (u.expand s).degree (.inl x) = u.degree x * s := by
  rw [degree_neighbors (u.simple_expand h.inj s),hits.plus,
    hits.eq_zero.mpr (u.old_old x),zero_add,hits_prod,degree_eq,← hits.eq_card,hits,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : u.atEdge i x <;> simp [hits,old_new,hi]

include h in
theorem degree_new [Fintype E] [Fintype V] (i : E) (a : Fin s) :
    (u.expand s).degree (.inr (i,a)) = s+1 := by
  have opp (x : V) : (u.expand s).rel (.inr (i,a)) (.inl x) ↔ u.atEdge i x :=
    ⟨fun e => (u.old_new _ _ _).mp ((u.expand s).rel_symm e),
      fun e => (u.expand s).rel_symm ((u.old_new _ _ _).mpr e)⟩
  rw [degree_neighbors (u.simple_expand h.inj s),hits.plus,hits.congr opp,count_ends h,hits_prod]
  have one (j : E) : hits (fun b => (u.expand s).rel (.inr (i,a)) (.inr (j,b))) =
      if i = j then s-1 else 0 := by
    by_cases hj : i = j
    · subst j
      rw [if_pos rfl,hits.congr (q := fun b => a ≠ b) (by intro b; simp [new_new]),
        hits_off,Fintype.card_fin]
    · rw [if_neg hj, hits.eq_zero]
      simp [new_new,hj]
  simp_rw [one]
  rw [Fintype.sum_ite_eq]
  have := a.isLt
  omega

include h in
theorem divisible_expand [Fintype E] [Fintype V] (hu : u.Divisible (s+1)) :
    (u.expand s).Divisible (s+1) := by
  rintro (x|⟨i,a⟩)
  · rw [degree_old h]
    exact dvd_mul_of_dvd_left (hu x) _
  rw [degree_new h]

end Ports
end
end TorsionRealization.Design
