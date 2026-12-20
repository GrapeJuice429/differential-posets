import BinaryRegular

/-! # One fixed nine-slot schedule, transported to each star at eight -/

namespace TorsionRealization.Eight.Chen
open Binary Finset Graph
open scoped Classical
noncomputable section

abbrev Slot := Round.Point 5 ⊕ Fin 3
local instance slotEq : DecidableEq Slot := Classical.typeDecidableEq _
local instance pointEq : DecidableEq (Round.Point 5) := Classical.typeDecidableEq _
def six : Finset Slot := univ.image Sum.inl
def three : Finset Slot := univ.image Sum.inr
def index : Slot → Round.Point 5 := Sum.elim id (fun _ => none)
def color : Slot → ZMod 5 := Sum.elim (fun _ => 0) (fun i => i.val)
def pair (u i j : Slot) : Prop := paired (color u) (index i) (index j)
def attach := picks ∅ pair (fun _ => False)

/-- Three outside slots go on factors 0, 1, 2 of the same cyclic
one-factorization of the six designated slots. -/
def schedule : Finset (Finset Slot) := family six three ∅ attach

lemma split : six ∪ three = univ := by ext (i|j) <;> simp [six,three]
lemma size_six : six.card = 6 := by
  rw [six,card_image_of_injective _ Sum.inl_injective,card_univ]
  simp [Round.Point]
lemma size_three : three.card = 3 := by
  rw [three,card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]
lemma dis : Disjoint six three := by
  apply disjoint_left.mpr
  rintro (i|j) <;> simp [six,three]

lemma matched : Matching six three ∅ pair (fun _ => False) := by
  have c : Chart six univ index := by
    constructor
    · rintro (i|u) hi (j|v) hj h <;> simp [six,index] at hi hj h ⊢
      exact h
    · ext i
      exact iff_of_true (mem_image.mpr ⟨Sum.inl i,by simp [six],rfl⟩) (mem_univ _)
  have k : Set.InjOn color ↑three := by
    rintro (i|u) hi (j|v) hj h <;> simp [three] at hi hj
    have e := congrArg ZMod.val h
    change (u.val : ZMod 5).val = (v.val : ZMod 5).val at e
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at e
    exact congrArg Sum.inr (Fin.ext e)
  have t := (plain_scheme (n := 5) (by decide)).transfer c k (fun _ _ => mem_univ _)
  rw [image_empty] at t
  exact t

lemma valid : Local univ six ∅ schedule ∧ saving schedule = 26 := by
  have h : Packing six ∅ := by constructor <;> simp
  have c := matched.choice h
  have nw := card_pos.mp (show 0 < three.card by rw [size_three]; decide)
  have l := c.local_family h dis nw (by rw [size_six]; decide)
    (by rw [size_six,card_empty]; decide)
  have k := c.saving_eq h dis nw
  rw [split,show marked (∅ : Finset (Finset Slot)) = ∅ by simp [marked]] at l
  rw [split,size_six,size_three,card_empty,selected_empty,card_univ] at k
  have z : Fintype.card Slot = 9 := by simp [Slot,Round.Point]
  rw [z] at k
  exact ⟨l,by unfold schedule attach; omega⟩

lemma blocks_six : base six ∅ = six.powersetCard 2 := by
  ext b
  simp [mem_base,mem_powersetCard]

lemma count : schedule.card = 16 := by
  have h : Packing six ∅ := by constructor <;> simp
  rw [schedule,family,card_insert_of_notMem (h.aug_not_out dis),
    card_image_of_injOn (h.aug_inj dis),blocks_six,card_powersetCard,size_six]
  decide

lemma outside_size {u : Slot} (hu : u ∈ three) (b) (hb : b ∈ pencil schedule u) :
    b.card = 3 := by
  have h : Packing six ∅ := by constructor <;> simp
  obtain ⟨hb,ub⟩ := mem_pencil.mp hb
  rcases mem_family.mp hb with rfl|⟨q,hq,rfl⟩
  · exact size_three
  have qc : q.card = 2 := (mem_powersetCard.mp (blocks_six ▸ hq)).2
  have up := (h.augmented_outside dis hu hq).mp ub
  have eq : added three attach q = {u} := by
    ext v
    rw [mem_added,mem_singleton]
    exact ⟨fun hv => (matched.choice h).only hq hv.1 hu hv.2 up,by rintro rfl; exact ⟨hu,up⟩⟩
  rw [h.aug_card dis hq,qc,eq,card_singleton]

/-- Every designated slot occurs five times and every outside slot four.
Hence the omitted edge needs one singleton here and each private slot five. -/
lemma replication (i : Slot) : reps schedule i = if i ∈ six then 5 else 4 := by
  split
  · rename_i hi
    simpa [size_six] using valid.1.slot _ hi
  · rename_i hn
    have h : i ∈ three := (mem_union.mp (split.symm ▸ mem_univ i : i ∈ six ∪ three)).resolve_left hn
    have k := valid.1.parts.pencil_sum (mem_univ i)
    have e (b) (hb : b ∈ pencil schedule i) : b.card - 1 = 2 := by rw [outside_size h b hb]
    rw [sum_congr rfl e,sum_const,smul_eq_mul,card_univ,
      show Fintype.card Slot = 9 by simp [Slot,Round.Point]] at k
    rw [reps_eq_card]
    omega

lemma completed_count : schedule.card + 1 + 2 * 5 = 27 := by rw [count]

variable {V : Type} {S T : Finset V} {f : Slot → V}

lemma relabel (st : S ⊆ T) (ht : T.card = 9) (hs : S.card = 6) :
    ∃ f : Slot → V, Chart univ T f ∧ six.image f = S := by
  haveI : Nonempty V := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨i⟩
  let a (i : (univ : Finset Slot)) : Fin 2 := if i.val ∈ six then 1 else 0
  let b (i : T) : Fin 2 := if i.val ∈ S then 1 else 0
  have hits1 {W : Type} (R U : Finset W) (h : R ⊆ U) :
      hits (fun i : U => (if i.val ∈ R then (1:Fin 2) else 0) = 1) = R.card := by
    rw [hits.congr (q := fun i : U => i.val ∈ R) (fun i => by simp), hits.sub U (· ∈ R)]
    have k : @filter W (· ∈ R) (fun _ => Classical.propDecidable _) U = R := by
      ext i; simp only [mem_filter]
      exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
    rw [k]
  obtain ⟨e,he⟩ := match_labels a b
    (by simp [Slot,Round.Point,ht])
    (fun u hu => by
      have eq : u = 1 := by omega
      rw [eq]
      exact (hits1 six univ (subset_univ _)).trans
        (size_six.trans (hs.symm.trans (hits1 S T st).symm)))
  obtain ⟨f,c,h⟩ := Chart.of_equiv e
  have iff (i : Slot) : f i ∈ S ↔ i ∈ six := by
    have g := he ⟨i,mem_univ _⟩
    change (if (e ⟨i,mem_univ _⟩).val ∈ S then (1:Fin 2) else 0) =
      (if i ∈ six then 1 else 0) at g
    rw [← h ⟨i,mem_univ _⟩] at g
    split_ifs at g <;> simp_all only [zero_ne_one,one_ne_zero]
  refine ⟨f,c,?_⟩
  ext v
  constructor
  · rintro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (iff i).mpr hi
  · intro hv
    obtain ⟨i,_,rfl⟩ := c.cover (st hv)
    exact mem_image.mpr ⟨i,(iff i).mp hv,rfl⟩

lemma copy_valid (c : Chart univ T f) (im : six.image f = S) :
    Local T S ∅ (rename f schedule) ∧ saving (rename f schedule) = 26 := by
  have h := valid.1
  have inj : Function.Injective f := fun i j => c.inj (mem_univ i) (mem_univ j)
  have mem (i : Slot) : f i ∈ S ↔ i ∈ six := by simp [← im,inj.eq_iff]
  refine ⟨⟨c.move h.parts,?_,?_,?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (im.symm ▸ hv : v ∈ six.image f)
    rw [h.parts.reps_map c.inj (mem_univ i),← im,card_image_of_injective _ inj]
    simpa using h.slot i hi
  · intro v hv no
    obtain ⟨i,hi,rfl⟩ := c.cover hv
    rw [h.parts.reps_map c.inj hi,← im,card_image_of_injective _ inj]
    exact h.out i hi (mt (mem i).mpr no)
  · intro b hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    rw [← im,← image_inter _ _ inj,card_image_of_injective _ inj]
    exact h.parity _ hq
  · intro A _ a out rel
    obtain ⟨x,hx,r⟩ := h.collapse (a ∘ f)
      (fun i hi hn => out _ (c.inside hi) (mt (mem i).mp hn)) ((h.parts.sum_rename c.inj a).mp rel)
    refine ⟨x,hx,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (im.symm ▸ hv : v ∈ six.image f)
    exact r _ hi
  · rw [← valid.2,saving,rename,sum_image]
    · simp [card_image_of_injective _ inj,saving]
    intro b _ d _ eq
    exact Finset.image_injective inj eq

end
end TorsionRealization.Eight.Chen
