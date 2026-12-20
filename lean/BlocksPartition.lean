import BlocksCount

/-!
# Pair partitions under restriction and relabeling

The incidence double count is phrased for the pencil through a point.
Deleting selected zero labels will preserve the pencil sizes. The proof
checks that distinct surviving blocks cannot coincide after deletion.
-/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section

variable {V W : Type}

/-- Blocks through a specified vertex. -/
def pencil (F : Finset (Finset V)) (v : V) := F.filter (fun b => v ∈ b)

@[simp] lemma mem_pencil {F : Finset (Finset V)} {v : V} {b : Finset V} :
    b ∈ pencil F v ↔ b ∈ F ∧ v ∈ b := mem_filter

lemma reps_eq_card (F : Finset (Finset V)) (x : V) :
    reps F x = (pencil F x).card := by
  unfold reps
  rw [hits.sub F (fun b => x ∈ b)]
  congr 1
  ext b
  simp

namespace PairPartition
variable {S T : Finset V} {F : Finset (Finset V)}

theorem build (non : ∀ b ∈ F, b.Nonempty) (ins : ∀ b ∈ F, b ⊆ S)
    (cover : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ b ∈ F, i ∈ b ∧ j ∈ b)
    (unique : ∀ ⦃i j : V⦄, i ≠ j → ∀ ⦃b c⦄, b ∈ F → c ∈ F →
      i ∈ b → j ∈ b → i ∈ c → j ∈ c → b = c) : PairPartition S F := by
  refine ⟨non, ins, ?_⟩
  intro i hi j hj ne
  obtain ⟨b,hb,hbi,hbj⟩ := cover i hi j hj ne
  exact ⟨⟨b,hb⟩, ⟨hbi,hbj⟩, fun c hc => Subtype.ext (unique ne c.2 hb hc.1 hc.2 hbi hbj)⟩

variable (h : PairPartition S F)
include h

theorem unique {v w : V} (ne : v ≠ w) {b c} (hb : b ∈ F) (hc : c ∈ F)
    (hvb : v ∈ b) (hwb : w ∈ b) (hvc : v ∈ c) (hwc : w ∈ c) : b = c :=
  congrArg Subtype.val ((h.single v (h.inside b hb hvb) w (h.inside b hb hwb) ne).unique
    (y₁ := ⟨b,hb⟩) (y₂ := ⟨c,hc⟩) ⟨hvb,hwb⟩ ⟨hvc,hwc⟩)

theorem cover {i j : V} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    ∃ b ∈ F, i ∈ b ∧ j ∈ b := by
  obtain ⟨b,hb,_⟩ := h.single _ hi _ hj ne
  exact ⟨b,b.property,hb⟩

theorem pencil_sum {x : V} (hx : x ∈ S) :
    ∑ b ∈ pencil F x, (b.card - 1) = S.card - 1 := by
  have f (b) (hb : b ∈ pencil F x) :
      b.card - 1 = ∑ v ∈ S.erase x, if v ∈ b then 1 else 0 := by
    have k : (S.erase x).filter (· ∈ b) = b.erase x := by
      ext v
      rw [mem_filter, mem_erase, mem_erase]
      exact ⟨fun hv => ⟨hv.1.1,hv.2⟩, fun hv => ⟨⟨hv.1,h.inside _ (mem_pencil.1 hb).1 hv.2⟩,hv.2⟩⟩
    rw [← card_filter, k, card_erase_of_mem (mem_pencil.mp hb).2]
  rw [sum_congr rfl f, sum_comm]
  have one (v : V) (hv : v ∈ S.erase x) :
      (∑ b ∈ pencil F x, if v ∈ b then 1 else 0) = 1 := by
    have nv := mem_erase.mp hv
    obtain ⟨c,hc,cv,cx⟩ := h.cover nv.2 hx nv.1
    rw [← card_filter, card_eq_one]
    use c
    ext b
    rw [mem_filter, mem_pencil, mem_singleton]
    exact ⟨fun hb => h.unique nv.1 hb.1.1 hc hb.2 hb.1.2 cv cx, by
      rintro rfl
      exact ⟨⟨hc,cx⟩,cv⟩⟩
  rw [sum_congr rfl one]
  simp [card_erase_of_mem hx]

variable [dv : DecidableEq V]

/-- Delete vertices while retaining two witnesses in every old block. -/
theorem trim (ts : T ⊆ S) (enough : ∀ b ∈ F, 1 < (b ∩ T).card) :
    PairPartition T (F.image (· ∩ T)) := by
  apply build
  · intro b hb
    obtain ⟨b,bf,rfl⟩ := mem_image.mp hb
    exact card_pos.mp (lt_trans Nat.zero_lt_one (enough b bf))
  · intro b hb
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact inter_subset_right
  · intro i hi j hj ne
    obtain ⟨b,hb,bi,bj⟩ := h.cover (ts hi) (ts hj) ne
    exact ⟨b ∩ T,mem_image_of_mem _ hb,mem_inter.mpr ⟨bi,hi⟩,mem_inter.mpr ⟨bj,hj⟩⟩
  · intro i j ne b c hb hc hi hj ki kj
    obtain ⟨b,bf,rfl⟩ := mem_image.mp hb
    obtain ⟨c,cf,rfl⟩ := mem_image.mp hc
    rw [h.unique ne bf cf (mem_inter.mp hi).1 (mem_inter.mp hj).1
      (mem_inter.mp ki).1 (mem_inter.mp kj).1]

theorem reps_trim (enough : ∀ b ∈ F, 1 < (b ∩ T).card) {v : V} (hv : v ∈ T) :
    reps (F.image (· ∩ T)) v = reps F v := by
  have heq : dv = Classical.typeDecidableEq V := Subsingleton.elim _ _
  subst dv
  rw [reps_eq_card, reps_eq_card, pencil, filter_image]
  have e : F.filter (fun b => v ∈ b ∩ T) = pencil F v := by ext b; simp [hv]
  rw [e]
  apply card_image_of_injOn
  intro b hb c hc he
  change b ∩ T = c ∩ T at he
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (enough b (mem_pencil.mp hb).1)
  apply h.unique ne (mem_pencil.mp hb).1 (mem_pencil.mp hc).1
    (mem_inter.mp hi).1 (mem_inter.mp hj).1
  · exact (mem_inter.mp (show i ∈ c ∩ T from he ▸ hi)).1
  · exact (mem_inter.mp (show j ∈ c ∩ T from he ▸ hj)).1

end PairPartition
end
end TorsionRealization
