import Splice
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Iterate an extension, then number the vertices of each rank.
The output uses exactly the incidence matrix conventions of the positive theorem. -/

namespace Differential.Chain
open Splice

structure Slice where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [dx : DecidableEq X]
  [dy : DecidableEq Y]
  M : X → Y → ℚ
  binary : Binary M
  cols : Cols M

attribute [instance] Slice.fx Slice.fy Slice.dx Slice.dy

def size (s : Slice) := Fintype.card s.X

def bottom : Slice where
  X := Fin 1
  Y := Fin 0
  M := fun _ _ => 0
  binary := fun _ _ => Or.inl rfl
  cols := fun i => i.elim0

def Next (r : ℚ) (s t : Slice) : Prop :=
  Rows t.M ∧ ∃ e : s.X ≃ t.Y, Step r s.M (fun i j => t.M i (e j))

def attach {r : ℚ} (hr : 0 < r) (s : Slice) {Z : Type} [Fintype Z] [DecidableEq Z]
    (M : Z → s.X → ℚ) (h : Binary M) (hs : Step r s.M M) : Slice where
  X := Z
  Y := s.X
  M := M
  binary := h
  cols := columns hr h hs

theorem next_attach {r : ℚ} (hr : 0 < r) (s : Slice) {Z : Type} [Fintype Z] [DecidableEq Z]
    (M : Z → s.X → ℚ) (h : Binary M) (hs : Step r s.M M) (hrows : Rows M) :
    Next r s (attach hr s M h hs) := ⟨hrows, Equiv.refl _, hs⟩

structure Block (r : ℚ) (L : ℕ) (s : Slice) where
  path : ℕ → Slice
  zero : path 0 = s
  step : ∀ i, i < L → Next r (path i) (path (i+1))

variable {r : ℚ} {L : ℕ} (b : ∀ s : Slice, Block r L s)

/-- The states at the ends of successively appended blocks. -/
def ends : ℕ → Slice
  | 0 => bottom
  | j+1 => (b (ends j)).path L

def chain (n : ℕ) := (b (ends b (n/L))).path (n%L)

theorem chain_at (hL : 0 < L) (j k : ℕ) (hk : k ≤ L) :
    chain b (L*j+k) = (b (ends b j)).path k := by
  unfold chain
  rw [Nat.mul_add_div hL, Nat.mul_add_mod]
  rcases lt_or_eq_of_le hk with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.add_zero]
  · subst k; rw [Nat.div_self hL, Nat.mod_self, Block.zero, ends]

theorem chain_next (hL : 0 < L) (n : ℕ) : Next r (chain b n) (chain b (n+1)) := by
  have h (j k : ℕ) (hk : k < L) :
      Next r (chain b (L*j+k)) (chain b (L*j+k+1)) := by
    rw [Nat.add_assoc, chain_at b hL _ k (by omega), chain_at b hL _ (k+1) (by omega)]
    exact (b _).step k hk
  exact Nat.div_add_mod n L ▸ h (n/L) (n%L) (Nat.mod_lt n hL)

theorem chain_zero : chain b 0 = bottom := by
  simp [chain, ends, Block.zero]

theorem chain_ends (hL : 0 < L) (j : ℕ) : chain b (L*j) = ends b j :=
  (chain_at b hL j 0 (Nat.zero_le L)).trans (b _).zero

theorem chain_growth (hL : 0 < L) (c : ℕ)
    (hc : ∀ s, c * size s ≤ size ((b s).path L)) (j : ℕ) :
    c^j ≤ size (chain b (L*j)) := by
  rw [chain_ends b hL]
  induction j with
  | zero => simp [ends, bottom, size]
  | succ j ih =>
    rw [pow_succ', ends]
    exact le_trans (Nat.mul_le_mul_left c ih) (hc _)

section Number
noncomputable section
variable (s : ℕ → Slice) (h : ∀ n, Next r (s n) (s (n+1)))

def label (n : ℕ) : Fin (size (s n)) ≃ (s n).X := (Fintype.equivFin _).symm

def bridge (n : ℕ) : (s n).X ≃ (s (n+1)).Y := Classical.choose (h n).2

def mat (n : ℕ) (i : Fin (size (s (n+1)))) (j : Fin (size (s n))) : ℚ :=
  (s (n+1)).M (label s (n+1) i) (bridge s h n (label s n j))

theorem mat_binary (n : ℕ) : Binary (mat s h n) :=
  fun _ _ => (s (n+1)).binary _ _

theorem mat_rows (n : ℕ) : Rows (mat s h n) := by
  intro i
  obtain ⟨j,hj⟩ := (h n).1 (label s _ i)
  exact ⟨(label s n).symm ((bridge s h n).symm j), by simpa [mat] using hj⟩

theorem mat_gram (n : ℕ) (i j : Fin (size (s n))) :
    (∑ w, mat s h n w i * mat s h n w j) =
    (∑ z, (s n).M (label s n i) z * (s n).M (label s n j) z) +
      if i=j then r else 0 := by
  have hs : Step r (s n).M (fun w x => (s (n+1)).M w (bridge s h n x)) :=
    Classical.choose_spec (h n).2
  have h1 := hs (label s n i) (label s n j)
  simp only [Equiv.apply_eq_iff_eq] at h1
  exact ((label s (n+1)).sum_comp (fun w =>
    (s (n+1)).M w (bridge s h n (label s n i)) *
    (s (n+1)).M w (bridge s h n (label s n j)))).trans h1

theorem mat_first (hz : s 0 = bottom) : Bottom r (mat s h 0) := by
  intro i j
  have hE : IsEmpty (s 0).Y := by rw [hz]; exact inferInstanceAs (IsEmpty (Fin 0))
  rw [mat_gram, Fintype.sum_empty, zero_add]

theorem mat_step (n : ℕ) : Step r (mat s h n) (mat s h (n+1)) := by
  intro i j
  rw [mat_gram]
  congr 1
  exact (((label s n).trans (bridge s h n)).sum_comp
    (fun z => (s (n+1)).M (label s (n+1) i) z * (s (n+1)).M (label s (n+1) j) z)).symm

end
end Number

end Differential.Chain
