import BlocksCount

/-! # Local block test for differential posets (realization, §2) -/

namespace TorsionRealization
open Finset Matrix
open scoped Classical
noncomputable section

variable {P V : Type} [Fintype P] [Fintype V] {r : ℕ}

/-- The first two levels. Different points share precisely one line.
A line is incident with at least one point. -/
structure Stars (r : ℕ) (P V : Type) [Fintype P] [Fintype V] where
  positive : 0 < r
  points : Fintype.card P = r
  star : P → Finset V
  size : ∀ p, (star p).card = r + 1
  pair : ∀ p q, p ≠ q → ∃! v, v ∈ star p ∧ v ∈ star q
  covered : ∀ v, ∃ p, v ∈ star p

namespace Stars

variable (S : Stars r P V)

def deg (v : V) : ℕ := hits fun p => v ∈ S.star p

def D : Matrix V P ℤ := incidence fun v p => v ∈ S.star p

theorem dot [DecidableEq P] (i j : P) :
    (∑ v, S.D v i * S.D v j) = 1 + if i = j then (r : ℤ) else 0 := by
  rw [show (∑ v, S.D v i * S.D v j) =
    (hits (fun v => v ∈ S.star i ∧ v ∈ S.star j) : ℤ) from
    incidence_dot (· ∈ S.star i) (· ∈ S.star j)]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, hits.congr (q := fun v => v ∈ S.star i)
      (fun _ => and_self_iff), hits.member, S.size]
    push_cast
    exact add_comm _ _
  · rw [if_neg h, hits.eq_one.2 (S.pair i j h)]
    simp

lemma common_unique {p q : P} {v w : V} (hne : v ≠ w)
    (hvp : v ∈ S.star p) (hwp : w ∈ S.star p)
    (hvq : v ∈ S.star q) (hwq : w ∈ S.star q) : p = q := by
  by_contra hn
  exact hne ((S.pair _ _ hn).unique ⟨hvp,hvq⟩ ⟨hwp,hwq⟩)

end Stars

/-- One pair partition for each point with a nonnegative deficit at every line. -/
structure Layout (S : Stars r P V) where
  family : P → Finset (Finset V)
  partitions : ∀ p, PairPartition (S.star p) (family p)
  capacity : ∀ v, (∑ p, reps (family p) v) ≤ r + S.deg v

namespace Layout
variable {S : Stars r P V} (A : Layout S)

/-- Number of additional singleton covers required at a vertex. -/
def extra (v : V) := r + S.deg v - ∑ p, reps (A.family p) v

/-- Index type of the third rank. -/
abbrev Top := (Σ p : P, ↥(A.family p)) ⊕ (Σ v : V, Fin (A.extra v))

def row : A.Top → Finset V
  | Sum.inl ⟨_, b⟩ => b.val
  | Sum.inr ⟨v, _⟩ => {v}

def C : Matrix A.Top V ℤ := incidence fun b v => v ∈ A.row b

lemma row_nonempty (b : A.Top) : (A.row b).Nonempty := by
  rcases b with (⟨p,b⟩ | ⟨v,k⟩)
  · exact (A.partitions p).nonempty _ b.2
  · exact singleton_nonempty _

lemma total (v : V) : hits (fun b => v ∈ A.row b) = r + S.deg v := by
  rw [hits.plus, hits.sigma, hits.sigma]
  have e (u : V) : hits (fun j : Fin (A.extra u) => v ∈ A.row (.inr ⟨u,j⟩)) =
      if v = u then A.extra u else 0 := by
    by_cases h : v = u <;> simp [hits, row, h]
  simp_rw [e]
  rw [Fintype.sum_ite_eq]
  exact Nat.add_sub_of_le (A.capacity v)

lemma together {v w : V} (h : v ≠ w) :
    hits (fun b => v ∈ A.row b ∧ w ∈ A.row b) =
    hits (fun p => v ∈ S.star p ∧ w ∈ S.star p) := by
  rw [hits.plus, (hits.eq_zero (p := fun b => v ∈ A.row (.inr b) ∧ w ∈ A.row (.inr b))).mpr ?_,
    add_zero, hits.sigma]
  · refine sum_congr rfl fun p _ => ?_
    simp only [row]
    rw [(A.partitions p).count h]
    split <;> simp_all
  · rintro ⟨u,k⟩ ⟨h1,h2⟩
    exact h ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)

lemma gram [DecidableEq V] (i j : V) :
    (∑ b, A.C b i * A.C b j) = (∑ p, S.D i p * S.D j p) + if i = j then (r : ℤ) else 0 := by
  rw [show (∑ b, A.C b i * A.C b j) =
    (hits (fun b => i ∈ A.row b ∧ j ∈ A.row b) : ℤ) from
    incidence_dot (fun b => i ∈ A.row b) (fun b => j ∈ A.row b),
    show (∑ p, S.D i p * S.D j p) =
    (hits (fun p => i ∈ S.star p ∧ j ∈ S.star p) : ℤ) from
    incidence_dot (fun p => i ∈ S.star p) (fun p => j ∈ S.star p)]
  by_cases h : i = j
  · subst j
    simp only [and_self, total, ↓reduceIte, Nat.cast_add, Stars.deg]
    exact add_comm _ _
  · rw [if_neg h, A.together h, add_zero]

/-- The local pair test gives exactly the differential identities. -/
theorem toPrefix [DecidableEq P] [DecidableEq V] : Prefix r S.D A.C where
  pos := S.positive
  points := S.points
  lines := incidence_binary _
  blocks := incidence_binary _
  lines_nonempty := incidence_rows S.covered
  blocks_nonempty := incidence_rows A.row_nonempty
  stars := S.dot
  gram := A.gram

/-- The constructed matrices occur in an actual ordinary poset. -/
theorem occurs : Occurs r S.D A.C := A.toPrefix.occurs

theorem injective : Function.Injective A.C.mulVecLin := A.toPrefix.injective

lemma extra_pos {v : V} (h : (∑ p, reps (A.family p) v) < r + S.deg v) :
    0 < A.extra v := Nat.sub_pos_of_lt h

end Layout
end
end TorsionRealization
