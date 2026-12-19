import System

/-!
# Joining two marked prefixes to a finite differential poset

The old last map T has rows indexed by X and columns indexed by Y.
The new ranks are sums of tensor-indexed sets.  Rows of each new incidence
matrix are in the higher rank.  Theorems below verify the commutator,
zero-one entries and the existence of a predecessor for each new vertex.
-/

namespace Differential.Splice

variable {X Y Q R Q₀ Q₁ Q₂ R₀ R₁ R₂ : Type}

/-- Index set of a new rank. -/
abbrev V (Q R X Y : Type) := (Q × X) ⊕ (R × Y)

/-- The matrix has zero-one entries. -/
def Binary (M : X → Y → ℚ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1

/-- Each row has a one. -/
def Rows (M : X → Y → ℚ) : Prop := ∀ i, ∃ j, M i j = 1

/-- Each column has a one. -/
def Cols (M : X → Y → ℚ) : Prop := ∀ j, ∃ i, M i j = 1

/-- The differential relation at the rank shared by M and N. -/
def Step (r : ℚ) [Fintype Y] [Fintype Q] [DecidableEq X]
    (M : X → Y → ℚ) (N : Q → X → ℚ) : Prop :=
  ∀ i j, (∑ w, N w i * N w j) =
    (∑ z, M i z * M j z) + if i = j then r else 0

/-- The bottom relation for a marked prefix. -/
def Bottom (r : ℚ) [Fintype Q] [DecidableEq X] (A : Q → X → ℚ) : Prop :=
  ∀ i j, (∑ w, A w i * A w j) = if i = j then r else 0

variable {r : ℚ}

theorem columns [Fintype Y] [Fintype Q] [DecidableEq X]
    {M : X → Y → ℚ} {N : Q → X → ℚ} (hr : 0 < r) (hN : Binary N) (h : Step r M N) : Cols N := by
  intro i
  by_contra hn
  have hz : ∀ w, N w i = 0 := fun w => (hN w i).resolve_right (fun hw => hn ⟨w, hw⟩)
  have hs := h i i
  simp [hz] at hs
  have hpos : 0 ≤ ∑ z, M i z * M i z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  linarith

section Maps

variable [DecidableEq X] [DecidableEq Y]

/-- Even transition, with one lower-left off-diagonal block. -/
def lower [DecidableEq Q₀] [DecidableEq R₁]
    (T : X → Y → ℚ) (A : Q₁ → Q₀ → ℚ) (B : R₁ → R₀ → ℚ)
    (e : Q₀) (f : R₁) : V Q₁ R₁ X Y → V Q₀ R₀ X Y → ℚ
  | .inl (a, x), .inl (b, y) => if x = y then A a b else 0
  | .inl _, .inr _ => 0
  | .inr (a, y), .inl (b, x) => if a = f then if b = e then T x y else 0 else 0
  | .inr (a, x), .inr (b, y) => if x = y then B a b else 0

/-- Odd transition, with one upper-right off-diagonal block. -/
def upper [DecidableEq Q₁] [DecidableEq R₀]
    (T : X → Y → ℚ) (A : Q₁ → Q₀ → ℚ) (B : R₁ → R₀ → ℚ)
    (e : Q₁) (f : R₀) : V Q₁ R₁ X Y → V Q₀ R₀ X Y → ℚ
  | .inl (a, x), .inl (b, y) => if x = y then A a b else 0
  | .inl (a, x), .inr (b, y) => if a = e then if b = f then T x y else 0 else 0
  | .inr _, .inl _ => 0
  | .inr (a, x), .inr (b, y) => if x = y then B a b else 0

variable {T : X → Y → ℚ} {A : Q₁ → Q₀ → ℚ} {B : R₁ → R₀ → ℚ}

theorem lower_binary [DecidableEq Q₀] [DecidableEq R₁] (e : Q₀) (f : R₁)
    (hT : Binary T) (hA : Binary A) (hB : Binary B) :
    Binary (lower T A B e f) := by
  rintro (⟨a,x⟩ | ⟨a,x⟩) (⟨b,y⟩ | ⟨b,y⟩)
  · by_cases h : x = y <;> simp [lower, h, hA a b]
  · simp [lower]
  · by_cases h : a = f <;> by_cases h' : b = e <;> simp [lower, h, h', hT y x]
  · by_cases h : x = y <;> simp [lower, h, hB a b]

theorem upper_binary [DecidableEq Q₁] [DecidableEq R₀] (e : Q₁) (f : R₀)
    (hT : Binary T) (hA : Binary A) (hB : Binary B) :
    Binary (upper T A B e f) := by
  rintro (⟨a,x⟩ | ⟨a,x⟩) (⟨b,y⟩ | ⟨b,y⟩)
  · by_cases h : x = y <;> simp [upper, h, hA a b]
  · by_cases h : a = e <;> by_cases h' : b = f <;> simp [upper, h, h', hT x y]
  · simp [upper]
  · by_cases h : x = y <;> simp [upper, h, hB a b]

theorem lower_rows [DecidableEq Q₀] [DecidableEq R₁] (T : X → Y → ℚ)
    (e : Q₀) (f : R₁) (hA : Rows A) (hB : Rows B) :
    Rows (lower T A B e f) := by
  rintro (⟨a,x⟩ | ⟨a,y⟩)
  · obtain ⟨b, hb⟩ := hA a
    exact ⟨.inl (b,x), by simp [lower, hb]⟩
  · obtain ⟨b, hb⟩ := hB a
    exact ⟨.inr (b,y), by simp [lower, hb]⟩

theorem upper_rows [DecidableEq Q₁] [DecidableEq R₀] (T : X → Y → ℚ)
    (e : Q₁) (f : R₀) (hA : Rows A) (hB : Rows B) :
    Rows (upper T A B e f) := by
  rintro (⟨a,x⟩ | ⟨a,y⟩)
  · obtain ⟨b, hb⟩ := hA a
    exact ⟨.inl (b,x), by simp [upper, hb]⟩
  · obtain ⟨b, hb⟩ := hB a
    exact ⟨.inr (b,y), by simp [upper, hb]⟩

end Maps

section Steps

variable [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
  [Fintype Q₀] [Fintype Q₂] [Fintype R₀] [Fintype R₂]
  [DecidableEq Q₁] [DecidableEq R₁]
  {A : Q₁ → Q₀ → ℚ} {A' : Q₂ → Q₁ → ℚ}
  {B : R₁ → R₀ → ℚ} {B' : R₂ → R₁ → ℚ}

/-- The common rank has an even offset. The lower and upper marked
incidences in the R prefix agree. -/
theorem even_step [DecidableEq R₀] [DecidableEq R₂]
    (T : X → Y → ℚ) (e : Q₁) (g : R₀) (f : R₂)
    (hA : Step r A A') (hB : Step r B B') (mark : ∀ j, B' f j = B j g) :
    Step r (upper T A B e g) (lower T A' B' e f) := by
  unfold Step at hA hB
  rintro (⟨a,x⟩ | ⟨a,x⟩) (⟨b,y⟩ | ⟨b,y⟩)
  · by_cases h : x = y <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, upper, ite_mul,
        mul_ite, hA, h, Ne.symm, Finset.sum_ite_irrel, add_comm, add_left_comm]
  · by_cases ha : a = e <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, upper, ite_mul,
        mul_ite, mark, ha]
  · by_cases hb : b = e <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, upper, ite_mul,
        mul_ite, mark, hb]
  · by_cases h : x = y <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, upper, ite_mul,
        mul_ite, hB, h, Ne.symm]

/-- The common rank has an odd offset. The lower and upper marked incidences
in the Q prefix agree. -/
theorem odd_step [DecidableEq Q₀] [DecidableEq Q₂]
    (T : X → Y → ℚ) (g : Q₀) (e : Q₂) (f : R₁)
    (hA : Step r A A') (hB : Step r B B') (mark : ∀ i, A' e i = A i g) :
    Step r (lower T A B g f) (upper T A' B' e f) := by
  unfold Step at hA hB
  rintro (⟨a,x⟩ | ⟨a,x⟩) (⟨b,y⟩ | ⟨b,y⟩)
  · by_cases h : x = y <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, upper, ite_mul,
        mul_ite, hA, h, Ne.symm]
  · by_cases hb : b = f <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, upper, ite_mul,
        mul_ite, mark, hb]
  · by_cases ha : a = f <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, upper, ite_mul,
        mul_ite, mark, ha]
  · by_cases h : x = y <;>
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, lower, upper, ite_mul,
        mul_ite, hB, h, Ne.symm, Finset.sum_ite_irrel, add_comm, add_left_comm]

end Steps

section Initial

variable [DecidableEq X] [DecidableEq R₀]

/-- The first new matrix has columns indexed by X itself. -/
def start (T : X → Y → ℚ) (A : Q₁ → Q₀ → ℚ) (e : Q₀) (f : R₀) :
    V Q₁ R₀ X Y → X → ℚ
  | .inl (a, x), y => if x = y then A a e else 0
  | .inr (a, y), x => if a = f then T x y else 0

variable {T : X → Y → ℚ} {A : Q₁ → Q₀ → ℚ}

theorem start_binary (e : Q₀) (f : R₀) (hT : Binary T) (hA : Binary A) :
    Binary (start T A e f) := by
  rintro (⟨a,x⟩ | ⟨a,x⟩) y
  · by_cases h : x = y <;> simp [start, h, hA a e]
  · by_cases h : a = f <;> simp [start, h, hT y x]

theorem start_rows [Subsingleton Q₀] [Subsingleton R₀]
    (e : Q₀) (f : R₀) (hT : Cols T) (hA : Rows A) : Rows (start T A e f) := by
  rintro (⟨a,x⟩ | ⟨a,y⟩)
  · obtain ⟨b, hb⟩ := hA a
    rw [Subsingleton.elim b e] at hb
    exact ⟨x, by simp [start, hb]⟩
  · obtain ⟨x, hx⟩ := hT y
    exact ⟨x, by simp [start, Subsingleton.elim a f, hx]⟩

theorem start_step [Fintype X] [Fintype Y] [Fintype Q₁] [Fintype R₀] [DecidableEq Q₀]
    (T : X → Y → ℚ) (e : Q₀) (f : R₀) (hA : Bottom r A) :
    Step r T (start T A e f) := by
  intro x y
  have ha := hA e e
  rw [if_pos rfl] at ha
  by_cases h : x = y <;>
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, start, ite_mul, mul_ite,
      Finset.sum_ite_irrel, h, Ne.symm, ha, add_comm]

/-- The first odd transition is the general odd identity with an empty
predecessor for R and a singleton initial rank for Q. -/
theorem first_step [DecidableEq Y] [DecidableEq Q₀] [DecidableEq Q₁]
    [DecidableEq Q₂] [Fintype X] [Fintype Y] [Fintype Q₀] [Fintype Q₂]
    [Fintype R₁] [Subsingleton Q₀] {A' : Q₂ → Q₁ → ℚ} {B : R₁ → R₀ → ℚ}
    (T : X → Y → ℚ) (e : Q₀) (g : Q₂) (f : R₀)
    (hA : Step r A A') (hB : Bottom r B) (mark : ∀ i, A' g i = A i e) :
    Step r (start T A e f) (upper T A' B g f) := by
  let Z : R₀ → Empty → ℚ := fun _ _ => 0
  have hz : Step r Z B := by
    intro i j
    simp only [Fintype.sum_empty, zero_add]
    exact hB i j
  have he (i : V Q₁ R₀ X Y) (x : X) :
      lower T A Z e f i (.inl (e,x)) = start T A e f i x := by
    rcases i with ⟨a,x⟩ | ⟨a,y⟩ <;> simp [lower, start]
  intro i j
  rw [odd_step T e g f hA hz mark i j, Fintype.sum_sum_type]
  simp only [Fintype.sum_empty, add_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ e]
  simp only [he]

end Initial

end Differential.Splice
