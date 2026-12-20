import BinaryCost

/-!
# From perfect matchings to parallel classes

A matching is allowed either to pair the four slots of every quartet
internally or to avoid all its internal pairs. In the former case the
quartet itself replaces the two internal pairs in that class.
-/
namespace TorsionRealization.Binary
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {S W : Finset V} {R : Finset (Finset V)}
  {mates : V → V → V → Prop} {full : V → Prop}

structure Matching (S W : Finset V) (R : Finset (Finset V))
    (mates : V → V → V → Prop) (full : V → Prop) : Prop where
  symm : ∀ ⦃u⦄, u ∈ W → ∀ ⦃i j⦄, i ∈ S → j ∈ S → mates u i j → mates u j i
  partner : ∀ u ∈ W, ∀ i ∈ S, ∃! j, j ∈ S ∧ i ≠ j ∧ mates u i j
  disjoint : ∀ ⦃u v⦄, u ∈ W → v ∈ W → ∀ ⦃i j⦄, i ∈ S → j ∈ S →
    i ≠ j → mates u i j → mates v i j → u = v
  single : ∀ ⦃u v⦄, u ∈ W → v ∈ W → full u → full v → u = v
  internal : ∀ ⦃u⦄, u ∈ W → ∀ ⦃q⦄, q ∈ R → ∀ ⦃i j⦄, i ∈ q → j ∈ S →
    i ≠ j → mates u i j → (j ∈ q ↔ full u)

def picks (R : Finset (Finset V)) (mates : V → V → V → Prop) (full : V → Prop)
    (u : V) (b : Finset V) : Prop :=
  if b ∈ R then full u else ∃ i j, i ≠ j ∧ b = {i,j} ∧ mates u i j

lemma picks_quartet {u q} (hq : q ∈ R) : picks R mates full u q ↔ full u := by
  simp [picks, hq]

namespace Matching
variable (m : Matching S W R mates full) (h : Packing S R)
include m h

lemma pair_iff {i j u} (hu : u ∈ W) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    picks R mates full u {i,j} ↔ mates u i j := by
  have n : ({i,j} : Finset V) ∉ R := by
    intro he
    have := h.size _ he
    simp [ne] at this
  rw [picks, if_neg n]
  refine ⟨?_,fun e => ⟨i,j,ne,rfl,e⟩⟩
  rintro ⟨x,y,_,e,hxy⟩
  have ix : i = x ∨ i = y := by simpa using (show i ∈ ({x,y} : Finset V) by rw [← e]; simp)
  have jx : j = x ∨ j = y := by simpa using (show j ∈ ({x,y} : Finset V) by rw [← e]; simp)
  rcases ix with rfl|rfl <;> rcases jx with he|he
  · exact (ne he.symm).elim
  · rwa [he]
  · rw [he]
    exact m.symm hu (he ▸ hj) hi hxy
  · exact (ne he.symm).elim

lemma through {i j u b} (hu : u ∈ W) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (ij : mates u i j) (hb : b ∈ base S R) (ib : i ∈ b) :
    picks R mates full u b ↔ j ∈ b := by
  by_cases r : b ∈ R
  · rw [picks_quartet r, m.internal hu r ib hj ne ij]
  have hc := (unmodified hb r).1.2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (b.erase i).card by rw [card_erase_of_mem ib,hc]; decide)
  obtain ⟨nx,xb⟩ := mem_erase.mp hx
  have xs := h.parts.inside _ hb xb
  rw [sub_pair_eq nx.symm ib xb hc, m.pair_iff h hu hi xs nx.symm]
  constructor
  · intro k
    have e := (m.partner _ hu _ hi).unique ⟨hj,ne,ij⟩ ⟨xs,nx.symm,k⟩
    simp [e]
  · intro k
    have eq := (mem_insert.mp k).resolve_left ne.symm
    rwa [← mem_singleton.mp eq]

theorem choice : Choice S W R (picks R mates full) := by
  constructor
  · intro b hb u v hu hv pb qb
    by_cases r : b ∈ R
    · exact m.single hu hv ((picks_quartet r).mp pb) ((picks_quartet r).mp qb)
    have hc := (unmodified hb r).1.2
    obtain ⟨i,ib,j,jb,ne⟩ := one_lt_card.mp (show 1 < b.card by omega)
    have hi := h.parts.inside _ hb ib
    have hj := h.parts.inside _ hb jb
    rw [sub_pair_eq ne ib jb hc, m.pair_iff h hu hi hj ne] at pb
    rw [sub_pair_eq ne ib jb hc, m.pair_iff h hv hi hj ne] at qb
    exact m.disjoint hu hv hi hj ne pb qb
  · intro u hu i hi
    obtain ⟨j,⟨hj,ne,ij⟩,_⟩ := m.partner _ hu _ hi
    obtain ⟨b,hb,ib,jb⟩ := h.parts.cover hi hj ne
    refine ⟨b,⟨hb,ib,(m.through h hu hi hj ne ij hb ib).mpr jb⟩,?_⟩
    rintro c ⟨hc,ic,pc⟩
    exact h.parts.unique ne hc hb ic ((m.through h hu hi hj ne ij hc ic).mp pc) ib jb

omit m h in
lemma selected_eq :
    selected W R (picks R mates full) = R.card * (W.filter full).card := by
  have eq (q) (hq : q ∈ R) :
      (added W (picks R mates full) q).card = (W.filter full).card := by
    congr 1
    ext v
    rw [mem_added, mem_filter, picks_quartet hq]
  rw [selected, sum_congr rfl eq, sum_const, smul_eq_mul]

end Matching
end
end TorsionRealization.Binary
