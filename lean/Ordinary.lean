import Growth
import Integral
import Oscillation
import Mathlib.Order.Cover

/-!
# Ordinary differential posets and the incidence formulation

The order theoretic statements use the actual cover relation of a partial
order. The two counting identities are stated as equalities of cardinalities
of finite sets. We turn an arbitrary such poset into matrices, and go in
the other direction by taking the reflexive transitive closure of the
one-step edges and identifying its covers.
-/
noncomputable section
namespace Differential
open Finset
open scoped Classical

/-- Count those members of a finite enumerated rank satisfying both tests. -/
def common {m : ℕ} (s t : Fin m → Prop) : ℕ :=
  (univ.filter fun i => s i ∧ t i).card

/-- Ordinary differential poset on X with parameter r and rank sizes p.
The level maps enumerate each fiber of the height function bijectively.
The last two fields count common upper and lower covers. On the diagonal
the count of upper covers exceeds that of lower covers by r. -/
structure Ordinary (r : ℕ) (p : ℕ → ℕ) (X : Type*) [PartialOrder X] where
  positive : 0 < r
  singleton : p 0 = 1
  height : X → ℕ
  level : ∀ n, Fin (p n) → X
  height_level : ∀ n i, height (level n i) = n
  injective : ∀ n, Function.Injective (level n)
  exhaustive : ∀ n x, height x = n → ∃ i, level n i = x
  least : ∃ x, height x = 0 ∧ ∀ y, x ≤ y
  increasing : ∀ x y, x < y → height x < height y
  graded : ∀ x y, x ⋖ y → height y = height x + 1
  bottom_count : ∀ i j,
    common (fun w => level 0 i ⋖ level 1 w) (fun w => level 0 j ⋖ level 1 w)
      = if i = j then r else 0
  count : ∀ n i j,
    common (fun w => level (n+1) i ⋖ level (n+2) w)
           (fun w => level (n+1) j ⋖ level (n+2) w) =
    common (fun v => level n v ⋖ level (n+1) i)
           (fun v => level n v ⋖ level (n+1) j) + if i = j then r else 0

/-- Common-neighbor counts are dot products of incidence vectors. -/
private lemma count_eq {m : ℕ} (s t : Fin m → Prop) (a b : Fin m → ℚ)
    (ha : ∀ i, a i = if s i then 1 else 0)
    (hb : ∀ i, b i = if t i then 1 else 0) :
    (∑ i, a i * b i) = (common s t : ℚ) := by
  unfold common
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rw [ha, hb]
  by_cases hs : s i <;> by_cases ht : t i <;> simp [hs, ht]

variable {r : ℕ} {p : ℕ → ℕ}

namespace Ordinary
variable {X : Type*} [PartialOrder X] (P : Ordinary r p X)

def incidence : Incidence.Matrices p :=
  fun n i j => if P.level n j ⋖ P.level (n+1) i then 1 else 0

lemma binary (n i j) : P.incidence n i j = 0 ∨ P.incidence n i j = 1 := by
  unfold incidence
  split <;> simp

lemma first (i j) :
    (∑ w, P.incidence 0 w i * P.incidence 0 w j) = if i=j then (r:ℚ) else 0 := by
  rw [count_eq (fun w => P.level 0 i ⋖ P.level 1 w) (fun w => P.level 0 j ⋖ P.level 1 w)
    (fun w => P.incidence 0 w i) (fun w => P.incidence 0 w j)
    (fun _ => rfl) (fun _ => rfl), P.bottom_count, Nat.cast_ite, Nat.cast_zero]

lemma step (n i j) :
    (∑ w, P.incidence (n+1) w i * P.incidence (n+1) w j) =
    (∑ v, P.incidence n i v * P.incidence n j v) + if i=j then (r:ℚ) else 0 := by
  rw [count_eq (fun w => P.level (n+1) i ⋖ P.level (n+2) w)
    (fun w => P.level (n+1) j ⋖ P.level (n+2) w)
    (fun w => P.incidence (n+1) w i) (fun w => P.incidence (n+1) w j)
    (fun _ => rfl) (fun _ => rfl),
    count_eq (fun v => P.level n v ⋖ P.level (n+1) i)
    (fun v => P.level n v ⋖ P.level (n+1) j)
    (fun v => P.incidence n i v) (fun v => P.incidence n j v)
    (fun _ => rfl) (fun _ => rfl), P.count, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]

include P
/-- The gap before rank n + 1 is at least floor((n+1)/2). -/
theorem gap_floor (n : ℕ) : p n + (n+1)/2 ≤ p (n+1) :=
  rank_gap_floor P.positive P.singleton P.incidence P.binary P.first P.step n

/-- Gaetz and Venkataramana, Conjecture 3.5. Every bound is eventually exceeded. -/
theorem rank_gap_limit (b : ℕ) : ∀ n, 2*b+1 ≤ n → p n + b < p (n+1) := by
  intro n hn
  have := P.gap_floor n
  omega

/-- Stanley and Zanello, Question 15(i), in an explicit strengthened form. -/
theorem difference_bound {k : ℕ} (hk : k ≤ r) (n : ℕ) :
    ((n/2 : ℕ):ℚ) ≤ iterDiff k (fun i => (p i : ℚ)) n :=
  rank_floor_bound P.positive P.singleton P.incidence P.binary P.first P.step hk n

theorem positive_rth {n : ℕ} (hn : 2 ≤ n) :
    0 < iterDiff r (fun i => (p i : ℚ)) n :=
  positive_rank_diffs P.positive P.singleton P.incidence P.binary P.first P.step le_rfl hn

theorem difference_power {k n t : ℕ} (hk : k ≤ r) (hn : 5*(t+r)^2 ≤ r*n) :
    (5:ℚ)^t ≤ iterDiff k (fun i => (p i : ℚ)) n :=
  rank_power_bound P.positive P.singleton P.incidence P.binary P.first P.step hk hn

end Ordinary

/-- A system of matrices gives a vertex of height n for each index in rank n. -/
structure Vertex {p : ℕ → ℕ} (A : Incidence.Matrices p) where
  height : ℕ
  index : Fin (p height)

namespace Vertex
variable {A : Incidence.Matrices p}

/-- Edges are exactly the entries equal to one between consecutive ranks. -/
inductive Edge : Vertex A → Vertex A → Prop
  | next {n : ℕ} {i : Fin (p n)} {j : Fin (p (n+1))} (h : A n j i = 1) :
      Edge ⟨n,i⟩ ⟨n+1,j⟩

variable {x y : Vertex A}

lemma edge_grade (h : Edge x y) : y.height = x.height + 1 := by cases h; rfl

lemma path_order (h : Relation.ReflTransGen Edge x y) :
    x = y ∨ x.height < y.height := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail y z hy e ih =>
    right
    rw [edge_grade e]
    rcases ih with rfl|hlt <;> omega

instance : PartialOrder (Vertex A) where
  le := Relation.ReflTransGen Edge
  le_refl := fun _ => .refl
  le_trans := fun _ _ _ h k => h.trans k
  le_antisymm := by
    intro x y h k
    rcases path_order h with he|hlt
    · exact he
    rcases path_order k with he|hgt
    · exact he.symm
    exact False.elim (hlt.asymm hgt)

lemma strict_height (h : x < y) : x.height < y.height :=
  (path_order h.le).resolve_left h.ne

lemma edge_lt (h : Edge x y) : x < y := by
  refine lt_of_le_not_ge (Relation.ReflTransGen.single h) ?_
  intro hy
  have hx := edge_grade h
  rcases path_order hy with he|hgt
  · rw [he] at hx; omega
  · omega

/-- No extra covers are introduced by taking the closure. -/
lemma cover_iff_edge : x ⋖ y ↔ Edge x y := by
  constructor
  · intro h
    have hpath : Relation.ReflTransGen Edge x y := h.le
    rcases hpath.cases_tail with he|⟨z,hz,e⟩
    · exact False.elim (h.lt.ne he.symm)
    rcases path_order hz with he|hlt
    · exact he.symm ▸ e
    have hxz : x < z := lt_of_le_of_ne hz (by intro hv; rw [hv] at hlt; exact (lt_irrefl _ hlt))
    exact False.elim (h.2 hxz (edge_lt e))
  · intro e
    refine ⟨edge_lt e, ?_⟩
    intro z hxz hzy
    have h1 := strict_height hxz
    have h2 := strict_height hzy
    have h3 := edge_grade e
    omega

lemma entry_cover (n : ℕ) (i : Fin (p n)) (j : Fin (p (n+1))) :
    (⟨n,i⟩ : Vertex A) ⋖ ⟨n+1,j⟩ ↔ A n j i = 1 := by
  rw [cover_iff_edge]
  constructor
  · intro h
    cases h with | next h => exact h
  · exact Edge.next

lemma least_of_rows (hp : p 0 = 1) (hrows : ∀ n i, ∃ j, A n i j = 1) :
    ∃ x : Vertex A, x.height = 0 ∧ ∀ y, x ≤ y := by
  let b : Fin (p 0) := ⟨0, by omega⟩
  refine ⟨⟨0,b⟩, rfl, ?_⟩
  rintro ⟨n,i⟩
  induction n with
  | zero =>
    have he : b = i := Fin.ext (by omega)
    rw [he]
  | succ n ih =>
    obtain ⟨j,hj⟩ := hrows n i
    exact Relation.ReflTransGen.tail (ih j) (Edge.next hj)

end Vertex

/-- Every binary incidence system with nonempty rows and singleton
bottom satisfying the differential identities gives an actual poset. -/
def of_matrices (hr : 0 < r) (hp : p 0 = 1) (A : Incidence.Matrices p)
    (h01 : ∀ n i j, A n i j = 0 ∨ A n i j = 1)
    (hrows : ∀ n i, ∃ j, A n i j = 1)
    (h0 : ∀ i j, (∑ w, A 0 w i * A 0 w j) = if i = j then (r : ℚ) else 0)
    (hS : ∀ n i j, (∑ w, A (n+1) w i * A (n+1) w j) =
      (∑ v, A n i v * A n j v) + if i = j then (r : ℚ) else 0) :
    Ordinary r p (Vertex A) := by
  have hentry (n i j) :
      A n i j = if (⟨n,j⟩ : Vertex A) ⋖ ⟨n+1,i⟩ then 1 else 0 := by
    rw [Vertex.entry_cover]
    rcases h01 n i j with hz|ho
    · simp [hz]
    · simp [ho]
  refine {
    positive := hr
    singleton := hp
    height := Vertex.height
    level := fun n i => ⟨n,i⟩
    height_level := fun _ _ => rfl
    injective := ?_
    exhaustive := ?_
    least := Vertex.least_of_rows hp hrows
    increasing := fun _ _ => Vertex.strict_height
    graded := fun _ _ e => Vertex.edge_grade (Vertex.cover_iff_edge.mp e)
    bottom_count := ?_
    count := ?_ }
  · intro n i j h
    cases h
    rfl
  · rintro n ⟨m,i⟩ he
    change m = n at he
    subst n
    exact ⟨i,rfl⟩
  · intro i j
    have hh := h0 i j
    rw [count_eq _ _ (fun w => A 0 w i) (fun w => A 0 w j)
      (fun w => hentry 0 w i) (fun w => hentry 0 w j)] at hh
    apply (Nat.cast_inj (R:=ℚ)).mp
    rw [Nat.cast_ite, Nat.cast_zero]
    exact hh
  · intro n i j
    have hh := hS n i j
    rw [count_eq _ _ (fun w => A (n+1) w i) (fun w => A (n+1) w j)
      (fun w => hentry (n+1) w i) (fun w => hentry (n+1) w j),
      count_eq _ _ (fun v => A n i v) (fun v => A n j v)
      (fun v => hentry n i v) (fun v => hentry n j v)] at hh
    apply (Nat.cast_inj (R:=ℚ)).mp
    rw [Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
    exact hh

/-- The sizes are those of the levels of a partially ordered set. -/
def Realized (r : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ (X : Type) (_ : PartialOrder X), Nonempty (Ordinary r p X)

/-- Stanley and Zanello, Question 15(ii). One infinite ordinary poset
has a strictly negative second difference at every positive multiple of 12. -/
theorem counterexample_one :
    ∃ p, Realized 1 p ∧ ∀ j : ℕ, 112^j ≤ p (12*j) ∧
      iterDiff 2 (fun n => (p n : ℚ)) (12*j+12) = -(p (12*j) : ℚ) := by
  obtain ⟨p,A,hp,hb,hr,h0,hS,hn⟩ := negative_second_differences
  exact ⟨p, ⟨Vertex A, inferInstance, ⟨of_matrices (r:=1) (by decide) hp A hb hr
    (by simpa using h0) (by simpa using hS)⟩⟩, hn⟩

theorem infinitely_many_drops :
    ∃ p, Realized 1 p ∧ ∀ N : ℕ, ∃ n, N ≤ n ∧
      2 * p (n+1) > p (n+2) + p n := by
  obtain ⟨p, hp, hn⟩ := counterexample_one
  refine ⟨p, hp, fun N => ⟨12*N+10, by omega, ?_⟩⟩
  have he := (hn N).2
  change ((p (12*N+12) : ℚ) - p (12*N+11)) - (p (12*N+11) - (p (12*N+10) : ℚ)) =
    -(p (12*N) : ℚ) at he
  have hpos : 0 < (p (12*N) : ℚ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < (112:ℕ)^N) (hn N).1
  have hgt : 2*(p (12*N+11) : ℚ) > p (12*N+12) + (p (12*N+10) : ℚ) := by
    linarith only [he,hpos]
  exact_mod_cast hgt

theorem counterexample_two :
    ∃ p, Realized 2 p ∧ ∀ j : ℕ, 201^j ≤ p (7*j) ∧
      iterDiff 3 (fun n => (p n : ℚ)) (7*j+7) ≤ -(p (7*j) : ℚ) := by
  obtain ⟨p,A,hp,hb,hr,h0,hS,hn⟩ := negative_third_differences
  exact ⟨p, ⟨Vertex A, inferInstance, ⟨of_matrices (r:=2) (by decide) hp A hb hr
    (by simpa using h0) (by simpa using hS)⟩⟩, hn⟩

theorem all_higher_orders_one :
    ∃ p, Realized 1 p ∧
      ∀ (q : ℚ), 1 < q → q^12 < 112 → ∀ (k : ℕ), 2 ≤ k → ∀ (B : ℚ) (N : ℕ),
        (∃ i, N ≤ i ∧ B*q^i < iterDiff k (fun n => (p n:ℚ)) i) ∧
        (∃ i, N ≤ i ∧ iterDiff k (fun n => (p n:ℚ)) i < -(B*q^i)) := by
  obtain ⟨p,A,hp,hb,hr,h0,hS,hn⟩ := oscillation_1
  exact ⟨p, ⟨Vertex A, inferInstance, ⟨of_matrices (r:=1) (by decide) hp A hb hr
    (by simpa using h0) (by simpa using hS)⟩⟩, hn⟩

theorem all_higher_orders_two :
    ∃ p, Realized 2 p ∧
      ∀ (q : ℚ), 1 < q → q^7 < 201 → ∀ (k : ℕ), 3 ≤ k → ∀ (B : ℚ) (N : ℕ),
        (∃ i, N ≤ i ∧ B*q^i < iterDiff k (fun n => (p n:ℚ)) i) ∧
        (∃ i, N ≤ i ∧ iterDiff k (fun n => (p n:ℚ)) i < -(B*q^i)) := by
  obtain ⟨p,A,hp,hb,hr,h0,hS,hn⟩ := oscillation_2
  exact ⟨p, ⟨Vertex A, inferInstance, ⟨of_matrices (r:=2) (by decide) hp A hb hr
    (by simpa using h0) (by simpa using hS)⟩⟩, hn⟩

end Differential
