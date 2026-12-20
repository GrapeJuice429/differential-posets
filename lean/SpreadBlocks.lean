import BlocksLocal

/-!
# Attaching outside vertices to prescribed parallel classes

Start from the full array before trimming. Keep the active part of each
block. Replace the zero block by the outside vertices and attach each
of these vertices to its own parallel class. This version permits the
specific shift construction used in the finite examples.
-/
namespace TorsionRealization.Core
open Finset
open scoped Classical
noncomputable section
variable {A X C : Type} [AddCommGroup A] [Fintype A] [Fintype X]
  {s : Rule A X} {O : Finset X}

/-- For every outside index there is a parallel class covering each
nonzero entry exactly once. Different indices use disjoint classes. -/
structure Spread (s : Rule A X) (O : Finset X) (C : Type) where
  row : X → C → Finset (A × X)
  inside : ∀ d ∈ O, ∀ c, row d c ∈ full s
  live : ∀ d ∈ O, ∀ c, row d c ≠ zeroes A X
  unique : ∀ d ∈ O, ∀ v : A × X, v.1 ≠ 0 → ∃! c, v ∈ row d c
  separate : ∀ d ∈ O, ∀ e ∈ O, ∀ c k, row d c = row e k → d = e ∧ c = k

namespace Spread
variable (D : Spread s O C)

def marked (d : X) (b : Finset (A × X)) := b = zeroes A X ∨ ∃ c, D.row d c = b

def alter (b : Finset (A × X)) :=
  b.filter (fun v => v.1 ≠ 0) ∪ ((O.filter fun d => D.marked d b).image (fun d => ((0:A),d)))

def blocks := (full s).image D.alter

lemma active {v : A × X} (h : v.1 ≠ 0) (b) : v ∈ D.alter b ↔ v ∈ b := by
  simp only [alter,mem_union,mem_filter,h,ne_eq,not_false_eq_true,and_true,mem_image]
  exact ⟨fun e => e.elim id fun ⟨_,_,t⟩ => (h (congrArg Prod.fst t.symm)).elim, Or.inl⟩

@[simp] lemma blank (x : X) (b) :
    ((0:A),x) ∈ D.alter b ↔ x ∈ O ∧ D.marked x b := by simp [alter]

lemma all_blank (b) (h : b = zeroes A X) (v : A × X) (hv : v ∈ D.alter b) : v.1 = 0 := by
  by_contra e
  have hh := (D.active e b).mp hv
  rw [h] at hh
  exact e (mem_zeroes.mp hh)

lemma mix {x : X} (hx : x ∈ O) {v : A × X} (hv : v.1 ≠ 0) :
    ∃! b, b ∈ full s ∧ v ∈ D.alter b ∧ ((0:A),x) ∈ D.alter b := by
  obtain ⟨c,hc,hu⟩ := D.unique x hx v hv
  refine ⟨D.row x c,⟨D.inside x hx c,(D.active hv _).mpr hc,
    (D.blank x _).mpr ⟨hx,Or.inr ⟨c,rfl⟩⟩⟩,?_⟩
  rintro b ⟨_,h,k⟩
  rcases ((D.blank x b).mp k).2 with e | ⟨z,rfl⟩
  · exact (hv (D.all_blank b e v h)).elim
  rw [hu z ((D.active hv _).mp h)]

lemma both_zero {x y : X} (ne : ((0:A),x) ≠ (0,y)) {b}
    (h : ((0:A),x) ∈ D.alter b) (k : ((0:A),y) ∈ D.alter b) :
    b = zeroes A X := by
  by_contra hz
  obtain ⟨hx,t⟩ := (D.blank x _).mp h
  obtain ⟨hy,u⟩ := (D.blank y _).mp k
  obtain ⟨c,rfl⟩ := t.resolve_left hz
  obtain ⟨a,e⟩ := u.resolve_left hz
  exact ne (Prod.ext rfl (D.separate x hx y hy c a e.symm).1)

lemma two_live (ha : 3 ≤ Fintype.card A) (b : Finset (A × X))
    (hb : b ∈ full s) (hne : b ≠ zeroes A X) :
    1 < (b.filter fun v => v.1 ≠ 0).card := by
  have small : (b.filter fun v => ¬v.1 ≠ 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨bi,ni⟩ := mem_filter.mp hi
    obtain ⟨bj,nj⟩ := mem_filter.mp hj
    have e := (not_not.mp ni).trans (not_not.mp nj).symm
    by_contra ne
    have sec : i.2 ≠ j.2 := fun k => ne (Prod.ext e k)
    apply hne
    rw [determined s hb bi bj ne,if_neg sec,if_pos ⟨not_not.mp ni,not_not.mp nj⟩]
  have large : 3 ≤ b.card := by
    rcases (in_full s).mp hb with ⟨x,rfl⟩ | rfl | ⟨i,j,h,rfl⟩
    · rwa [card_fiber]
    · contradiction
    · rw [trio_size s h]
  have := filter_card_add_filter_neg_card_eq_card (s := b) (fun v => v.1 ≠ 0)
  omega

lemma blanks_eq : D.alter (zeroes A X) = O.image (fun x => ((0:A),x)) := by
  ext ⟨a,x⟩
  by_cases h : a = 0
  · simp [h,marked]
  rw [D.active (v := (a,x)) h]
  simp [h, Ne.symm h]

lemma inj (ha : 3 ≤ Fintype.card A) : Set.InjOn D.alter ↑(full s) := by
  have eq {b c} (hb : b ∈ full s) (hc : c ∈ full s) (h : D.alter b = D.alter c)
      (hn : b ≠ zeroes A X) : b = c := by
    obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (two_live ha b hb hn)
    obtain ⟨bv,nv⟩ := mem_filter.mp hv
    obtain ⟨bw,nw⟩ := mem_filter.mp hw
    have pass {z : A × X} (nz : z.1 ≠ 0) : z ∈ b → z ∈ c := by
      rw [← D.active nz b,← D.active nz c,h]
      exact id
    rw [determined s hb bv bw ne,determined s hc (pass nv bv) (pass nw bw) ne]
  intro b hb c hc h
  by_cases hn : b = zeroes A X
  · by_cases he : c = zeroes A X
    · exact hn.trans he.symm
    exact (eq hc hb h.symm he).symm
  exact eq hb hc h hn

end Spread
end
end TorsionRealization.Core
