import WiringStars

/-! # Unique intersections in the modified complete graph -/
namespace TorsionRealization.Wiring
open Finset Graph
open scoped Classical
noncomputable section
variable {P S U : Type} (κ : U → S) [Fintype P] [Fintype U]

omit [Fintype U] in
lemma split_link (l : Link κ) : ∃ u v, l = link κ u v := by
  obtain ⟨⟨u,v⟩,h⟩ := l.2
  exact ⟨u,v,Subtype.ext h.symm⟩

lemma two_left (p q : P) (ne : p ≠ q) :
    ∃! v, v ∈ star κ (.inl p) ∧ v ∈ star κ (.inl q) := by
  obtain ⟨l,⟨h,k⟩,h'⟩ := intersection p q ne
  refine ⟨.inl l,by simp [h,k],?_⟩
  rintro (w|⟨x,y⟩|w) hs
  · exact congrArg Sum.inl (h' w ⟨(left_mem κ).mp hs.1,(left_mem κ).mp hs.2⟩)
  · exact (ne (((left_cross κ).mp hs.1).trans ((left_cross κ).mp hs.2).symm)).elim
  exact (right_out κ hs.1).elim

lemma mixed (p : P) (u : U) {v : Vtx κ P} (a : v ∈ star κ (.inl p))
    (b : v ∈ star κ (.inr u)) : v = .inr (.inl (p,u)) := by
  rcases v with (w|⟨x,y⟩|w)
  · exact (left_out κ b).elim
  · rw [(left_cross κ).mp a,(right_cross κ).mp b]
  exact (right_out κ a).elim

lemma shared_link {x y u v : U} (ne : x ≠ y)
    (a : Sum.inr (.inr (.inr (link κ u v))) ∈ star κ (P := P) (.inr x))
    (b : Sum.inr (.inr (.inr (link κ u v))) ∈ star κ (P := P) (.inr y)) :
    κ x ≠ κ y ∧ link κ u v = link κ x y := by
  rcases (link_mem κ).mp a with rfl | ⟨rfl,ha⟩ <;>
    rcases (link_mem κ).mp b with e | ⟨e,hb⟩
  · exact (ne e.symm).elim
  · subst y
    exact ⟨hb,rfl⟩
  · subst y
    exact ⟨Ne.symm ha,(links κ).mpr (Or.inr ⟨rfl,rfl,ha⟩)⟩
  exact (ne e.symm).elim

lemma two_right (x y : U) (ne : x ≠ y) :
    ∃! v, v ∈ star κ (P := P) (.inr x) ∧ v ∈ star κ (.inr y) := by
  let w : Vtx κ P := .inr (.inr (if κ x = κ y then .inl (κ x) else .inr (link κ x y)))
  refine ⟨w,?_,?_⟩
  · by_cases h : κ x = κ y <;> simp [w,h]
  rintro (a|⟨p,u⟩|s|l) ⟨h,k⟩
  · exact (left_out κ h).elim
  · exact (ne (((right_cross κ).mp h).trans ((right_cross κ).mp k).symm)).elim
  · have hs := (hub_mem κ).mp h
    have e := hs.symm.trans ((hub_mem κ).mp k)
    simp [w,hs,e]
  · obtain ⟨u,v,rfl⟩ := split_link κ l
    obtain ⟨h₁,h₂⟩ := shared_link κ ne h k
    simp [w,h₁,h₂]

lemma pair (p q : P ⊕ U) (ne : p ≠ q) :
    ∃! v, v ∈ star κ p ∧ v ∈ star κ q := by
  rcases p with p|x <;> rcases q with q|y
  · exact two_left κ p q fun e => ne (congrArg Sum.inl e)
  · exact ⟨.inr (.inl (p,y)),by simp,fun _ t => mixed κ p y t.1 t.2⟩
  · exact ⟨.inr (.inl (q,x)),by simp,fun _ t => mixed κ q x t.2 t.1⟩
  · exact two_right κ x y fun e => ne (congrArg Sum.inr e)

variable (onto : Function.Surjective κ) {r : ℕ} (hr : 0 < r)
  (card : Fintype.card P + Fintype.card U = r) [Fintype S]

def plan (onto : Function.Surjective κ) (hr : 0 < r)
    (card : Fintype.card P + Fintype.card U = r) : Stars r (P ⊕ U) (Vtx κ P) where
  positive := hr
  points := (Fintype.card_sum).trans card
  star := star κ
  size p := (size κ p).trans (congrArg Nat.succ card)
  pair := pair κ
  covered v := by
    rcases v with (a|⟨p,u⟩|s|l)
    · exact cases_line a (C := fun t => ∃ i : P ⊕ U, Sum.inl t ∈ star κ i)
        (fun p _ => ⟨.inl p,by simp⟩) (fun p => ⟨.inl p,by simp⟩)
    · exact ⟨.inl p,by simp⟩
    · obtain ⟨x,rfl⟩ := onto s
      exact ⟨.inr x,by simp⟩
    · obtain ⟨u,v,rfl⟩ := split_link κ l
      exact ⟨.inr u,by simp⟩

end
end TorsionRealization.Wiring
