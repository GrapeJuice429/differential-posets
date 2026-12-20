import TorsionPairing

/-!
# Singleton elimination and a spanning forest of two-term relations

The vertices are the old generators. Each two-term row is an undirected
edge. In each component choose a root, preferring a singleton row when
one is available. The chosen parent of each nonroot is a neighbor one step
closer to that root. Thus repeated elimination cannot contain a cycle.
-/
namespace TorsionRealization.Compression.Forest
open Matrix
open scoped Classical
noncomputable section

variable {B V : Type} [DecidableEq V] (C : Matrix B V ℤ)

def pin (i : V) := ∃ b, C b = Pi.single i 1

def pair (i j : V) := i ≠ j ∧ ∃ b, C b = Pi.single i 1 + Pi.single j 1

lemma pair_comm {i j} (h : pair C i j) : pair C j i := by
  obtain ⟨ne,b,hb⟩ := h
  exact ⟨ne.symm,b,hb.trans (add_comm _ _)⟩

inductive Walk : V → V → ℕ → Prop
  | nil (i : V) : Walk i i 0
  | cons {i j k n} : pair C i j → Walk j k n → Walk i k (n+1)

lemma Walk.join {i j k n m} (h : Walk C i j n) (g : Walk C j k m) : Walk C i k (m+n) := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

lemma Walk.reverse {i j n} (h : Walk C i j n) : Walk C j i n := by
  induction h with
  | nil i => exact .nil i
  | cons e _ ih =>
    have g := ih.join C (.cons (pair_comm C e) (.nil _))
    rwa [Nat.add_comm 1] at g

def connected : Setoid V where
  r i j := ∃ n, Walk C i j n
  iseqv := by
    constructor
    · exact fun i => ⟨0,.nil i⟩
    · rintro _ _ ⟨n,h⟩
      exact ⟨n,h.reverse C⟩
    · rintro _ _ _ ⟨_,h⟩ ⟨_,k⟩
      exact ⟨_,h.join C k⟩

abbrev Component := Quotient (connected C)

def component (i : V) : Component C := Quotient.mk _ i

def representative (c : Component C) : V :=
  if h : ∃ i, component C i = c ∧ pin C i then h.choose else Quotient.out c

lemma rep_component (c : Component C) : component C (representative C c) = c := by
  unfold representative
  split
  · rename_i h
    exact h.choose_spec.1
  exact Quotient.out_eq c

def root (i : V) := representative C (component C i)

@[simp] lemma root_component (i : V) : component C (root C i) = component C i :=
  rep_component _ _

@[simp] lemma root_fixed (i : V) : root C (root C i) = root C i :=
  congrArg (representative C) (root_component C i)

lemma root_pinned {i} (hi : pin C i) : pin C (root C i) := by
  have h : ∃ j, component C j = component C i ∧ pin C j := ⟨i,rfl,hi⟩
  rw [root,representative,dif_pos h]
  exact h.choose_spec.2

lemma same_root {i j} (h : pair C i j) : root C i = root C j := by
  have e : component C i = component C j :=
    Quotient.sound (show ∃ n, Walk C i j n from ⟨1,.cons h (.nil _)⟩)
  exact congrArg (representative C) e

lemma reachable (i : V) : ∃ n, Walk C i (root C i) n :=
  Quotient.exact (root_component C i).symm

def depth (i : V) := Nat.find (reachable C i)

lemma Walk.decompose {i j n} (h : Walk C i j n) :
    n = 0 ∧ i = j ∨ ∃ k m, n = m + 1 ∧ pair C i k ∧ Walk C k j m := by
  cases h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons e g => exact .inr ⟨_,_,rfl,e,g⟩

lemma depth_zero {i : V} : depth C i = 0 ↔ i = root C i := by
  constructor
  · intro h
    have g := Nat.find_spec (reachable C i)
    rw [show Nat.find (reachable C i) = 0 from h] at g
    exact ((g.decompose C).resolve_right (by simp)).2
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply Nat.find_min' (reachable C i)
    exact h ▸ Walk.nil _

lemma exists_parent (i : V) (ne : i ≠ root C i) :
    ∃ j, pair C i j ∧ depth C i = depth C j + 1 := by
  have g : Walk C i (root C i) (depth C i) := Nat.find_spec (reachable C i)
  obtain ⟨j,n,eq,e,h⟩ := (g.decompose C).resolve_left (fun k => ne k.2)
  have same := same_root C e
  rw [same] at h
  have lo : depth C j ≤ n := Nat.find_min' (reachable C j) h
  have hi : depth C i ≤ depth C j + 1 := by
    apply Nat.find_min' (reachable C i)
    rw [same]
    exact .cons e (Nat.find_spec (reachable C j))
  exact ⟨j,e,by omega⟩

def parent (i : V) := if e : i = root C i then i else (exists_parent C i e).choose

lemma parent_pair {i} (ne : i ≠ root C i) : pair C i (parent C i) := by
  rw [parent,dif_neg ne]
  exact (exists_parent C i ne).choose_spec.1

lemma parent_depth {i} (ne : i ≠ root C i) : depth C i = depth C (parent C i) + 1 := by
  rw [parent,dif_neg ne]
  exact (exists_parent C i ne).choose_spec.2

/-- One coordinate for each component not already killed by a singleton. -/
abbrev Retained := {i : V // i = root C i ∧ ¬pin C i}

end
end TorsionRealization.Compression.Forest
