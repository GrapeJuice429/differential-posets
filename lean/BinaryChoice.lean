import BinaryBase

/-!
# Adding outside lines along parallel classes

Each outside line chooses one parallel class. No block may be chosen
twice. Appending the outside lines in this way and adding the outside
set produces a partition of all pairs of the star.
-/
namespace TorsionRealization.Binary
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {S W : Finset V} {R : Finset (Finset V)} {pick : V → Finset V → Prop}

structure Choice (S W : Finset V) (R : Finset (Finset V)) (pick : V → Finset V → Prop) : Prop where
  only : ∀ ⦃b⦄, b ∈ base S R → ∀ ⦃u v⦄, u ∈ W → v ∈ W → pick u b → pick v b → u = v
  cover : ∀ u ∈ W, ∀ i ∈ S, ∃! b, b ∈ base S R ∧ i ∈ b ∧ pick u b

def added (W : Finset V) (pick : V → Finset V → Prop) (b : Finset V) :=
  W.filter fun u => pick u b

def augment (W : Finset V) (pick : V → Finset V → Prop) (b : Finset V) :=
  b ∪ added W pick b

def family (S W : Finset V) (R : Finset (Finset V)) (pick : V → Finset V → Prop) :=
  insert W ((base S R).image (augment W pick))

lemma mem_added {u b} : u ∈ added W pick b ↔ u ∈ W ∧ pick u b := mem_filter

lemma mem_aug {u b} : u ∈ augment W pick b ↔ u ∈ b ∨ u ∈ W ∧ pick u b := by
  rw [augment, mem_union, mem_added]

lemma mem_family {b} :
    b ∈ family S W R pick ↔ b = W ∨ ∃ c ∈ base S R, augment W pick c = b := by
  rw [family, mem_insert, mem_image]

lemma aug_mem {b} (hb : b ∈ base S R) : augment W pick b ∈ family S W R pick :=
  mem_family.mpr (.inr ⟨b,hb,rfl⟩)

lemma augmented_slot (d : Disjoint S W) {i b} (hi : i ∈ S) :
    i ∈ augment W pick b ↔ i ∈ b := by
  rw [mem_aug]
  simp [disjoint_left.mp d hi]

namespace Packing
variable (h : Packing S R) (d : Disjoint S W)
include h d

lemma augmented_outside {i b} (hi : i ∈ W) (hb : b ∈ base S R) :
    i ∈ augment W pick b ↔ pick i b := by
  rw [mem_aug]
  have n : i ∉ b := fun k => disjoint_left.mp d (h.parts.inside _ hb k) hi
  simp [n,hi]

lemma trim {b} (hb : b ∈ base S R) : augment W pick b ∩ S = b := by
  ext i
  rw [mem_inter]
  exact ⟨fun r => (augmented_slot d r.2).mp r.1, fun r =>
    ⟨mem_aug.mpr (.inl r), h.parts.inside _ hb r⟩⟩

lemma aug_inj : Set.InjOn (augment W pick) ↑(base S R) := by
  intro b hb c hc e
  exact (h.trim (pick := pick) d hb).symm.trans ((congrArg (· ∩ S) e).trans (h.trim d hc))

lemma aug_not_out : W ∉ (base S R).image (augment W pick) := by
  intro he
  obtain ⟨b,hb,e⟩ := mem_image.mp he
  obtain ⟨i,hi⟩ := h.parts.nonempty b hb
  exact disjoint_left.mp d (h.parts.inside _ hb hi) (e ▸ mem_aug.mpr (.inl hi))

lemma aug_disjoint {b} (hb : b ∈ base S R) : Disjoint b (added W pick b) :=
  disjoint_left.mpr fun _ hi hi' => disjoint_left.mp d (h.parts.inside _ hb hi) (mem_added.mp hi').1

lemma aug_card {b} (hb : b ∈ base S R) :
    (augment W pick b).card = b.card + (added W pick b).card :=
  card_union_of_disjoint (h.aug_disjoint d hb)

lemma slot_reps {i} (hi : i ∈ S) :
    reps (family S W R pick) i + (if i ∈ marked R then 2 else 0) = S.card - 1 := by
  have nh := disjoint_left.mp d hi
  have eq : pencil (family S W R pick) i = (pencil (base S R) i).image (augment W pick) := by
    ext b
    rw [mem_pencil, mem_family, mem_image]
    constructor
    · rintro ⟨rfl|⟨c,hc,rfl⟩,ib⟩
      · exact (nh ib).elim
      exact ⟨c,mem_pencil.mpr ⟨hc,(augmented_slot d hi).mp ib⟩,rfl⟩
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨hc,ic⟩ := mem_pencil.mp hc
      exact ⟨.inr ⟨c,hc,rfl⟩,(augmented_slot d hi).mpr ic⟩
  rw [reps_eq_card, eq, card_image_of_injOn]
  · rw [← reps_eq_card, h.pencil_card hi]
  · exact (h.aug_inj d).mono (fun _ hb => (mem_pencil.mp hb).1)

lemma parity {b} (hb : b ∈ family S W R pick) : Even (b ∩ S).card := by
  rcases mem_family.mp hb with rfl | ⟨c,hc,rfl⟩
  · rw [disjoint_iff_inter_eq_empty.mp d.symm, card_empty]
    decide
  rw [h.trim d hc]
  rcases h.sizes hc with e | e <;> rw [e] <;> decide

lemma lift_relations {A : Type*} [AddCommGroup A] (a : V → A)
    (hz : ∀ i ∈ W, a i = 0) (hrel : ∀ b ∈ family S W R pick, ∑ i ∈ b, a i = 0)
    (b) (hb : b ∈ base S R) : ∑ i ∈ b, a i = 0 := by
  have eq := hrel _ (aug_mem hb)
  rw [augment, sum_union (h.aug_disjoint d hb),
    sum_eq_zero (s := added W pick b) (f := a) (fun i hi => hz i (mem_added.mp hi).1),
    add_zero] at eq
  exact eq
end Packing

namespace Choice
variable (k : Choice S W R pick) (h : Packing S R) (d : Disjoint S W)
include k h d

lemma unique_mixed {i j b c} (hi : i ∈ S) (hj : j ∈ W) (hb : b ∈ base S R)
    (hc : c ∈ base S R) (ib : i ∈ augment W pick b) (jb : j ∈ augment W pick b)
    (ic : i ∈ augment W pick c) (jc : j ∈ augment W pick c) : b = c :=
  (k.cover _ hj _ hi).unique
    ⟨hb,(augmented_slot d hi).mp ib,(h.augmented_outside d hj hb).mp jb⟩
    ⟨hc,(augmented_slot d hi).mp ic,(h.augmented_outside d hj hc).mp jc⟩

lemma unique_out {i j b} (hi : i ∈ W) (hj : j ∈ W) (ne : i ≠ j)
    (hb : b ∈ family S W R pick) (ib : i ∈ b) (jb : j ∈ b) : b = W := by
  rcases mem_family.mp hb with e | ⟨c,hc,rfl⟩
  · exact e
  exact (ne (k.only hc hi hj ((h.augmented_outside d hi hc).mp ib)
    ((h.augmented_outside d hj hc).mp jb))).elim

theorem parts (non : W.Nonempty) : PairPartition (S ∪ W) (family S W R pick) := by
  apply PairPartition.build
  · intro b hb
    rcases mem_family.mp hb with rfl | ⟨c,hc,rfl⟩
    · exact non
    exact (h.parts.nonempty c hc).mono subset_union_left
  · intro b hb
    rcases mem_family.mp hb with rfl | ⟨c,hc,rfl⟩
    · exact subset_union_right
    exact union_subset_union (h.parts.inside c hc) (filter_subset _ _)
  · intro i hi j hj ne
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · obtain ⟨b,hb,ib,jb⟩ := h.parts.cover hi hj ne
      exact ⟨_,aug_mem hb, mem_aug.mpr (.inl ib), mem_aug.mpr (.inl jb)⟩
    · obtain ⟨b,⟨hb,ib,pb⟩,_⟩ := k.cover _ hj _ hi
      exact ⟨_,aug_mem hb, mem_aug.mpr (.inl ib), mem_aug.mpr (.inr ⟨hj,pb⟩)⟩
    · obtain ⟨b,⟨hb,jb,pb⟩,_⟩ := k.cover _ hi _ hj
      exact ⟨_,aug_mem hb, mem_aug.mpr (.inr ⟨hi,pb⟩), mem_aug.mpr (.inl jb)⟩
    · exact ⟨W,mem_family.mpr (.inl rfl),hi,hj⟩
  · intro i j ne b c hb hc ib jb ic jc
    by_cases iw : i ∈ W
    · by_cases jw : j ∈ W
      · exact (k.unique_out h d iw jw ne hb ib jb).trans (k.unique_out h d iw jw ne hc ic jc).symm
      rcases mem_family.mp hb with rfl|⟨b,hb1,rfl⟩
      · contradiction
      rcases mem_family.mp hc with rfl|⟨c,hc1,rfl⟩
      · contradiction
      have js := h.parts.inside _ hb1 ((mem_aug.mp jb).resolve_right (fun e => jw e.1))
      rw [k.unique_mixed h d js iw hb1 hc1 jb ib jc ic]
    rcases mem_family.mp hb with rfl|⟨b,hb1,rfl⟩
    · contradiction
    rcases mem_family.mp hc with rfl|⟨c,hc1,rfl⟩
    · contradiction
    have iS := h.parts.inside _ hb1 ((mem_aug.mp ib).resolve_right (fun e => iw e.1))
    by_cases jw : j ∈ W
    · rw [k.unique_mixed h d iS jw hb1 hc1 ib jb ic jc]
    have js := h.parts.inside _ hb1 ((mem_aug.mp jb).resolve_right (fun e => jw e.1))
    rw [h.parts.unique ne hb1 hc1 ((augmented_slot d iS).mp ib) ((augmented_slot d js).mp jb)
      ((augmented_slot d iS).mp ic) ((augmented_slot d js).mp jc)]

theorem outside_reps {u} (hu : u ∈ W) :
    reps (family S W R pick) u ≤ 1 + S.card / 2 := by
  let F := family S W R pick
  have wp : W ∈ pencil F u := mem_pencil.mpr ⟨mem_family.mpr (.inl rfl),hu⟩
  have step (b) (hb : b ∈ (pencil F u).erase W) : 2 ≤ b.card - 1 := by
    obtain ⟨ne,hb⟩ := mem_erase.mp hb
    obtain ⟨hb,ib⟩ := mem_pencil.mp hb
    obtain ⟨c,hc,rfl⟩ := (mem_family.mp hb).resolve_left ne
    rw [h.aug_card d hc]
    have pos := card_pos.mpr (show (added W pick c).Nonempty from
      ⟨u, mem_added.mpr ⟨hu,(h.augmented_outside d hu hc).mp ib⟩⟩)
    rcases h.sizes hc with e|e <;> omega
  have lead := sum_le_sum step
  rw [sum_const, smul_eq_mul, card_erase_of_mem wp] at lead
  have total := (k.parts h d ⟨u,hu⟩).pencil_sum (mem_union_right S hu)
  rw [← add_sum_erase _ _ wp, card_union_of_disjoint d] at total
  rw [reps_eq_card]
  change (pencil F u).card ≤ _
  have pos : 0 < W.card := card_pos.mpr ⟨u,hu⟩
  omega

end Choice
end
end TorsionRealization.Binary
