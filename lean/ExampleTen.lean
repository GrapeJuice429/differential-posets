import BinaryRegular

/-!
# A zero-torsion prefix at any parameter and a nonzero one at ten

The active edges at ten have offsets ±1 through ±4. The positive
offsets give the quartet at every point, placing one reduced end on
each active edge.
-/
namespace TorsionRealization.Binary
open Finset Differential
noncomputable section

def emptyPlan {r : ℕ} (hr : 0 < r) : Plan r (Fin r) where
  positive := hr
  points := Fintype.card_fin _
  slots _ := ∅
  marks _ := ∅
  save _ := r
  live := ∅
  noLoop := by simp
  inside _ := empty_subset _
  build _ := Template.empty r
  balance := by
    intro p q ne
    simp [load]
    omega
  supported := by simp
  reciprocal := by simp
  deficient := by simp
  connected := by simp

theorem zero_at {r : ℕ} (hr : 0 < r) : ZeroOn r (edgeRanks r (r*r)) := by
  apply (emptyPlan hr).zero rfl
  change (∑ _ : Fin r, r) = _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

namespace Ten

lemma size (x : ZMod 10) : (jumps 4 x).card = 8 := jumps_size (by decide) x

lemma marked_end {i j : ZMod 10} (h : j ∈ jumps 4 i) :
    j ∈ forward 4 i ↔ i ∉ forward 4 j := by
  rw [reverse (x := j)]
  exact ⟨fun h => disjoint_left.mp (directions (by decide : 2*4 < 10) i) h,
    fun hn => (mem_union.mp h).resolve_right hn⟩

lemma balance : Balanced 10 (jumps 4 : ZMod 10 → _) (forward 4) := by
  intro i j ne
  rw [load,load,size,size]
  by_cases h : j ∈ jumps 4 i
  · have k := jump_symm.mp h
    rw [if_pos ⟨h,k⟩,if_pos h,if_pos k]
    by_cases m : i ∈ forward 4 j
    · rw [if_neg (fun hh => (marked_end h).mp hh m),if_pos m]
    · rw [if_pos ((marked_end h).mpr m),if_neg m]
  · have k : i ∉ jumps 4 j := fun e => h (jump_symm.mp e)
    rw [if_neg (fun he => h he.1),if_neg h,if_neg k]
    decide

def plan : Plan 10 (ZMod 10) where
  positive := by decide
  points := ZMod.card 10
  slots := jumps 4
  marks := forward 4
  save _ := saved 10 8 1 1
  live := univ
  noLoop := no_loop (by decide)
  inside _ := subset_union_left
  build p := by
    rw [size,forward_size (by decide)]
    exact Template.single (by decide) (by decide) (by decide) (by decide)
  balance := balance
  supported i _ := ⟨_,succ_jump (by decide) i⟩
  reciprocal _ _ _ hj := ⟨mem_univ _,jump_symm.mp hj⟩
  deficient := by simp
  connected := by
    intro A a step i _ j _
    exact jump_connected a (show 0 < 4 by decide) (fun x y => step x (mem_univ _) y) i j

abbrev sizes := edgeRanks 10 (10 * saved 10 8 1 1)

theorem realize : Realizes 10 sizes 40 := by
  refine plan.realize ⟨0,mem_univ _⟩ ?_ ?_
  · change (∑ _ : ZMod 10, saved 10 8 1 1) = _
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
  · change (∑ i : ZMod 10, (jumps 4 i).card) = _
    simp [size]

theorem hyperbolic :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary 10 sizes X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 2 (by decide) 0)) := by
  obtain ⟨X,po,o,e,_⟩ := realize
  exact ⟨X,po,o,⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    (ordinary_prefix o).ten_pairing e⟩

end Ten
end
end TorsionRealization.Binary
