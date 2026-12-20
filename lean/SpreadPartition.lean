import SpreadBlocks

/-! # Pair uniqueness and counts after shifting -/
namespace TorsionRealization.Core.Spread
open Finset
open scoped Classical
noncomputable section
variable {A X C : Type} [AddCommGroup A] [Fintype A] [Fintype X]
  {s : Rule A X} {O : Finset X} (D : Spread s O C)
  (ha : 3 ≤ Fintype.card A) (ho : 2 ≤ O.card)

lemma member {b} (hb : b ∈ full s) : D.alter b ∈ D.blocks := mem_image_of_mem _ hb

include ha ho in
lemma nonempty {b} (hb : b ∈ full s) : (D.alter b).Nonempty := by
  by_cases h : b = zeroes A X
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < O.card by omega)
    rw [h,D.blanks_eq]
    exact ⟨_,mem_image_of_mem _ hx⟩
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_lt_one.trans (two_live ha b hb h))
  exact ⟨v,mem_union_left _ hv⟩

lemma subset (b) : D.alter b ⊆ slots A O := by
  rintro ⟨a,x⟩ h
  by_cases e : a = 0
  · subst a
    exact (mem_slots O _).mpr (Or.inr ((D.blank _ _).mp h).1)
  exact (mem_slots O _).mpr (Or.inl e)

lemma cover {v w : A × X} (hv : v ∈ slots A O) (hw : w ∈ slots A O) (ne : v ≠ w) :
    ∃ b ∈ D.blocks, v ∈ b ∧ w ∈ b := by
  rcases v with ⟨a,x⟩
  rcases w with ⟨b,y⟩
  by_cases ha : a = 0
  · subst a
    have hx : x ∈ O := by simpa using hv
    by_cases hb : b = 0
    · subst b
      have hy : y ∈ O := by simpa using hw
      exact ⟨_,D.member (zeroes_in s),(D.blank _ _).mpr ⟨hx,.inl rfl⟩,
        (D.blank _ _).mpr ⟨hy,.inl rfl⟩⟩
    obtain ⟨t,ht,hb,hx⟩ := (D.mix (v := (b,y)) hx hb).exists
    exact ⟨_,D.member ht,hx,hb⟩
  by_cases hb : b = 0
  · subst b
    have hy : y ∈ O := by simpa using hw
    obtain ⟨t,ht,ha,hy⟩ := (D.mix (v := (a,x)) hy ha).exists
    exact ⟨_,D.member ht,ha,hy⟩
  haveI : Nonempty X := ⟨x⟩
  obtain ⟨t,ht,hx,hy⟩ := (full_partition s).cover (mem_univ _) (mem_univ _) ne
  exact ⟨_,D.member ht,(D.active (v := (a,x)) ha _).mpr hx,(D.active (v := (b,y)) hb _).mpr hy⟩

lemma unique_block {v w : A × X} (ne : v ≠ w) {b c} (hb : b ∈ full s) (hc : c ∈ full s)
    (bi : v ∈ D.alter b) (bj : w ∈ D.alter b)
    (ci : v ∈ D.alter c) (cj : w ∈ D.alter c) : b = c := by
  rcases v with ⟨a,x⟩
  rcases w with ⟨k,y⟩
  by_cases ha : a = 0
  · subst a
    by_cases hk : k = 0
    · subst k
      exact (D.both_zero ne bi bj).trans (D.both_zero ne ci cj).symm
    exact (D.mix (v := (k,y)) ((D.blank _ _).mp bi).1 hk).unique ⟨hb,bj,bi⟩ ⟨hc,cj,ci⟩
  by_cases hk : k = 0
  · subst k
    exact (D.mix (v := (a,x)) ((D.blank _ _).mp bj).1 ha).unique ⟨hb,bi,bj⟩ ⟨hc,ci,cj⟩
  haveI : Nonempty X := ⟨x⟩
  rw [D.active (v := (a,x)) ha] at bi ci
  rw [D.active (v := (k,y)) hk] at bj cj
  exact (full_partition s).unique ne hb hc bi bj ci cj

include ha ho in
theorem partition : PairPartition (slots A O) D.blocks := by
  apply PairPartition.build
  · intro b h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact D.nonempty ha ho hb
  · intro b h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact D.subset _
  · exact fun _ h _ k => D.cover h k
  · intro i j ne b c hb hc bi bj ci cj
    obtain ⟨b,hf,rfl⟩ := mem_image.mp hb
    obtain ⟨c,hg,rfl⟩ := mem_image.mp hc
    rw [D.unique_block ne hf hg bi bj ci cj]

include ha in
lemma count (v) :
    reps D.blocks v = ((full s).filter (fun b => v ∈ D.alter b)).card := by
  have h (v : A × X) : pencil D.blocks v =
      ((full s).filter (fun b => v ∈ D.alter b)).image D.alter := by
    ext z
    rw [mem_pencil,blocks,mem_image,mem_image]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hv⟩
      exact ⟨b,mem_filter.mpr ⟨hb,hv⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨b,(mem_filter.mp hb).1,rfl⟩,(mem_filter.mp hb).2⟩
  rw [reps_eq_card,h]
  apply card_image_of_injOn
  exact (D.inj ha).mono (filter_subset _ _)

include ha in
theorem live_count [Nonempty X] (v : A × X) (hv : v.1 ≠ 0) :
    2 * reps D.blocks v = Fintype.card A * (Fintype.card X - 1) + 2 := by
  rw [D.count ha]
  simp_rw [D.active hv]
  have h := replication s ha v
  have eq : pencil (full s) v = (full s).filter (fun b => v ∈ b) := by ext b; simp
  rw [reps_eq_card,eq] at h
  simpa only [hv,if_false,add_zero] using h

include ha in
theorem blank_count [Fintype C] {x} (hx : x ∈ O) :
    reps D.blocks (0,x) = Fintype.card C + 1 := by
  have e : (full s).filter (fun b => ((0:A),x) ∈ D.alter b) =
      insert (zeroes A X) (univ.image (D.row x)) := by
    ext b
    simp only [mem_filter,D.blank,hx,true_and,marked,mem_insert,mem_image,mem_univ]
    exact ⟨And.right,fun h => ⟨h.elim (fun t => t.symm ▸ zeroes_in s)
      (fun ⟨c,t⟩ => t ▸ D.inside x hx c),h⟩⟩
  have nz : zeroes A X ∉ univ.image (D.row x) := by
    intro h
    obtain ⟨c,_,t⟩ := mem_image.mp h
    exact D.live x hx c t
  rw [D.count ha,e,card_insert_of_notMem nz,
    card_image_of_injective _ (show Function.Injective (D.row x) from
      fun c k h => (D.separate x hx x hx c k h).2),card_univ]

end
end TorsionRealization.Core.Spread
