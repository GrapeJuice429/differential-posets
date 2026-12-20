import WiringNetwork

/-!
# Completing the third rank

For an active vertex at an ordinary edge, each of its two stars fills
half its required replication. At an exceptional vertex each of three
stars fills a third. All other vertices require singleton blocks.
-/
namespace TorsionRealization.Wiring.Sheets
open Finset Graph Round Special
open scoped Classical
noncomputable section
variable {n y t r d : ℕ} {S A : Type} [AddCommGroup A] [Fintype A] [Fintype S] [NeZero n]
  {Q : Requests A S} {b : Batches n t A} {D : Supply Q b y}
  {B : Shape Q n r} {F : Rows Q n} (h : Sheets D B d F)
include h

lemma partition (i) : PairPartition (B.base.star i) (F i) := by
  rcases i with p|u
  · exact (h.core p).pp
  · exact (h.site u).pp

lemma ordinary {v : Vertex Q n} (ne : D.tags v ≠ .apex) (nz : D.label v ≠ 0) :
    (∑ p, reps (F p) v) = r + B.base.deg v := by
  have sat (i) (hv : v ∈ B.base.star i) : 2 * reps (F i) v = r+2 := by
    rcases i with p|u
    · exact (h.core p).sat v hv nz
    · apply (h.site u).edge v hv
      have k := mt (D.label_zero u hv).mpr nz
      cases e : D.tags v <;> simp_all
  have e := B.base.load_eq (fun p => reps (F p) v) v (r+2) sat
    (fun i hi => (h.partition i).off hi)
  dsimp only at e
  rw [B.active D ne nz] at e ⊢
  omega

lemma apex {v : Vertex Q n} (hv : D.tags v = .apex) :
    (∑ p, reps (F p) v) = r + B.base.deg v := by
  have sat (i) (hi : v ∈ B.base.star i) : 2 * (3 * reps (F i) v) = 2*(r+3) := by
    rcases i with p|u
    · obtain ⟨s,rfl,_⟩ := (D.apex_iff v).mp hv
      exact (right_out _ hi).elim
    rw [(h.site u).three v hi hv]
  have e := B.base.load_eq (fun p => 3 * reps (F p) v) v (2*(r+3)) sat
    (fun i hi => by dsimp only; rw [(h.partition i).off hi,mul_zero])
  dsimp only at e
  rw [← mul_sum] at e
  rw [(B.high D hv).1] at e ⊢
  omega

lemma full {v : Vertex Q n} (nz : D.label v ≠ 0) :
    (∑ p, reps (F p) v) = r + B.base.deg v := by
  by_cases hv : D.tags v = .apex
  · exact h.apex hv
  exact h.ordinary hv nz

lemma deficit {v : Vertex Q n} (hz : D.label v = 0) :
    (∑ p, reps (F p) v) < r + B.base.deg v := by
  have low (i) (hi : v ∈ B.base.star i) : 2 * reps (F i) v ≤ r+1 := by
    apply Nat.le_of_lt_succ
    rcases i with p|u
    · exact (h.core p).low v hi hz
    · exact (h.site u).low v hi ((D.label_zero u hi).mp hz)
  have e := B.base.load_bound (fun p => reps (F p) v) v (r+1) low
    (fun i hi => (h.partition i).off hi)
  dsimp only at e
  have le := B.low D (v := v) (fun w => (B.high D w).2 hz)
  have hr := B.positive
  have bound := Nat.mul_le_mul_right r le
  rw [Nat.mul_succ] at e
  by_cases h0 : B.base.deg v = 0
  · rw [h0,zero_mul] at e
    omega
  omega

def layout (h : Sheets D B d F) : Layout B.base where
  family := F
  partitions := h.partition
  capacity v := by
    by_cases e : D.label v = 0
    · exact (h.deficit e).le
    exact (h.full e).le

theorem zero (v) : 0 < h.layout.extra v ↔ D.label v = 0 := by
  change 0 < r + B.base.deg v - (∑ i, reps (F i) v) ↔ _
  rw [Nat.sub_pos_iff_lt]
  exact ⟨fun k => by by_contra e; exact k.ne (h.full e),h.deficit⟩

end
end TorsionRealization.Wiring.Sheets
