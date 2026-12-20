import BlocksLocal
import BlocksRelations

/-!
# Global presentation from synchronized local copies

For an ordinary edge every live occurrence has doubled multiplicity r+2.
A zero label at every end forces a singleton row. The compatibility theorem
reduces the group calculation to maps on the label groups at the points.
-/
namespace TorsionRealization
open Finset Matrix
open scoped Classical
noncomputable section
variable {P V A H : Type} [Fintype P] [Fintype V] [AddCommGroup A]
  [AddCommGroup H] {r : ℕ} {S : Stars r P V}

namespace Stars
variable (S)

lemma load_bound (f : P → ℕ) (v : V) (d : ℕ)
    (inStar : ∀ p, v ∈ S.star p → 2 * f p ≤ d)
    (outStar : ∀ p, v ∉ S.star p → f p = 0) :
    2 * ∑ p, f p ≤ S.deg v * d := by
  rw [deg, hits, mul_sum, sum_mul]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : v ∈ S.star p
  · simpa [hp] using inStar p hp
  · simp [hp, outStar p hp]

lemma load_eq (f : P → ℕ) (v : V) (d : ℕ)
    (inStar : ∀ p, v ∈ S.star p → 2 * f p = d)
    (outStar : ∀ p, v ∉ S.star p → f p = 0) :
    2 * ∑ p, f p = S.deg v * d := by
  rw [deg, hits, mul_sum, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : v ∈ S.star p
  · simpa [hp] using inStar p hp
  · simp [hp, outStar p hp]

end Stars

namespace Core

/-- A labelling can differ between the two ends of an edge. Its zero
status agrees at both ends, and a private vertex always has label zero. -/
structure Network (S : Stars r P V) (A : Type) [AddCommGroup A] where
  a : P → V → A
  live : V → Prop
  live_iff : ∀ p v, v ∈ S.star p → (live v ↔ a p v ≠ 0)
  deg_le : ∀ v, S.deg v ≤ 2
  two : ∀ v, live v → S.deg v = 2

namespace Network
variable (n : Network S A) {F : P → Finset (Finset V)}
  (L : ∀ p, Local r (S.star p) (n.a p) (F p))
include L

lemma full (v : V) (hv : n.live v) : ∑ p, reps (F p) v = r + S.deg v := by
  have h := S.load_eq (fun p => reps (F p) v) v (r+2)
    (fun p hp => (L p).sat v hp ((n.live_iff p v hp).mp hv)) (fun p hp => (L p).pp.off hp)
  dsimp only at h
  rw [n.two v hv] at h ⊢
  omega

lemma deficit (v : V) (hv : ¬n.live v) : ∑ p, reps (F p) v < r + S.deg v := by
  have h := S.load_bound (fun p => reps (F p) v) v (r+1)
    (fun p hp => Nat.le_of_lt_succ ((L p).low v hp
      (by by_contra hn; exact hv ((n.live_iff p v hp).mpr hn))))
    (fun p hp => (L p).pp.off hp)
  dsimp only at h
  have b := n.deg_le v
  have hr := S.positive
  have bound := Nat.mul_le_mul_right r b
  rw [Nat.mul_succ] at h
  by_cases h0 : S.deg v = 0
  · rw [h0,zero_mul] at h
    omega
  omega

def layout (L : ∀ p, Local r (S.star p) (n.a p) (F p)) : Layout S where
  family := F
  partitions := fun p => (L p).pp
  capacity v := by
    by_cases hv : n.live v
    · exact (n.full L v hv).le
    · exact (n.deficit L v hv).le

theorem outside_iff (v : V) : 0 < (n.layout L).extra v ↔ ¬ n.live v := by
  change 0 < r + S.deg v - ∑ p, reps (F p) v ↔ _
  rw [Nat.sub_pos_iff_lt]
  exact ⟨fun h k => (n.full L v k).not_lt h, n.deficit L v⟩

lemma project (π : A →+ H) (b : V → H)
    (compatible : ∀ p v, v ∈ S.star p → b v = π (n.a p v)) :
    Presentation.Rel (n.layout L).C b := by
  apply ((n.layout L).rel_iff b).mpr
  constructor
  · intro p
    exact ((L p).pp.valid_congr (f := b) (g := π ∘ n.a p) (compatible p)).mpr
      ((L p).valid.map π)
  · intro v hv
    obtain ⟨p,hp⟩ := S.covered v
    have hz : n.a p v = 0 := by
      by_contra hn
      exact (n.outside_iff L v).mp hv ((n.live_iff p v hp).mpr hn)
    rw [compatible p v hp, hz, map_zero]

lemma local_maps [DecidableEq V] :
    ∃ g : P → A →+ Cok (n.layout L).Cᵀ,
      ∀ p v, v ∈ S.star p → cls (n.layout L).C v = g p (n.a p v) := by
  refine Classical.axiomOfChoice (r := fun p (g : A →+ Cok (n.layout L).Cᵀ) =>
    ∀ v ∈ S.star p, cls (n.layout L).C v = g (n.a p v)) ?_
  intro p
  refine (L p).universal (cls (n.layout L).C) (fun _ hb => (n.layout L).relation p hb) ?_
  intro v hv hz
  apply (n.layout L).killed v
  exact (n.outside_iff L v).mpr fun k => ((n.live_iff p v hv).mp k) hz

end Network
end Core
end
end TorsionRealization
