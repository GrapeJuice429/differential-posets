import SmallDirections

/-!
# Ternary point bounds at twelve

The global inequality (13) forces a point of valence ten or eleven,
so at most one point is unused. At a high point, every nonzero projection
is either zero there or has at least five active lines.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  {A : Type*} [AddCommGroup A] [Fintype A] (D : Diagram 12 P V B)
  {a : V → A} {i : P}

theorem J_unused (hneg : ∀ x : A, x ≠ 0 → x ≠ -x)
    (h : D.valence a i = 0) : D.J a i = 0 := by
  have ho := D.opposite_square hneg a i
  rw [h] at ho
  unfold J
  rw [h]
  omega

theorem J_low (hneg : ∀ x : A, x ≠ 0 → x ≠ -x)
    (hi : 0 < D.valence a i) (hs : D.valence a i ≤ 9) : 6 ≤ D.J a i := by
  have ho := D.opposite_square hneg a i
  unfold J
  by_cases ht : D.valence a i = 9
  · rw [ht] at ho ⊢
    omega
  have ho' : 2 * (D.opposite a i : ℤ) ≤ (D.valence a i : ℤ) * D.valence a i := by
    exact_mod_cast ho
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (D.valence a i : ℤ) - 1 by omega)
    (show (0 : ℤ) ≤ 8 - (D.valence a i : ℤ) by omega)]

theorem J_ten (hneg : ∀ x : A, x ≠ 0 → x ≠ -x) (hs : D.valence a i ≤ 10) :
    -20 ≤ D.J a i := by
  by_cases h : D.valence a i = 0
  · rw [D.J_unused hneg h]
    decide
  by_cases h10 : D.valence a i = 10
  · have ho := D.opposite_square hneg a i
    unfold J
    rw [h10] at ho ⊢
    omega
  · exact le_trans (by decide : (-20 : ℤ) ≤ 6) (D.J_low hneg (by omega) (by omega))

theorem J_eleven (hneg : ∀ x : A, x ≠ 0 → x ≠ -x) (hs : D.valence a i = 11) :
    -48 ≤ D.J a i := by
  have ho := D.opposite_square hneg a i
  unfold J
  rw [hs] at ho ⊢
  omega

variable {D}

theorem Solution.ternary_high (ha : D.Solution a) (hneg : ∀ x : A, x ≠ 0 → x ≠ -x)
    (hn : a ≠ 0) : ∃ i, 10 ≤ D.valence a i := by
  by_contra! h
  have hle (i : P) : 0 ≤ D.J a i := by
    by_cases hi : D.valence a i = 0
    · exact (D.J_unused hneg hi).ge
    · exact le_trans (by decide : (0 : ℤ) ≤ 6) (D.J_low hneg (by omega) (by have := h i; omega))
  obtain ⟨i, hi⟩ := D.has_label hn
  have htot := ha.J_sum
  have hh := single_le_sum (f := fun i => D.J a i) (fun i _ => hle i) (mem_univ i)
  have hs := D.J_low hneg hi (by have := h i; omega)
  dsimp only at hh
  omega

theorem Solution.ternary_zero_unique (ha : D.Solution a) (hneg : ∀ x : A, x ≠ 0 → x ≠ -x)
    (hn : a ≠ 0) {j k : P} (hj : D.valence a j = 0) (hk : D.valence a k = 0) : j = k := by
  obtain ⟨i, hi⟩ := ha.ternary_high hneg hn
  exact ha.high_zero_unique (i := i) (by omega) (by omega) hj hk

section Vector

variable (D)

def Pure3 (a : V → Vec2 3) (i : P) : Prop :=
  ∃ x : Vec2 3, x ≠ 0 ∧ D.valence (project x a) i = 0

variable {D} {a : V → Vec2 3} {e : V}

theorem neg_vec3 : ∀ x : Vec2 3, x ≠ 0 → x ≠ -x := by decide

theorem Pure3.orient (h : D.Pure3 a i) (he : e ∈ D.live a i) :
    D.valence (project (a e) a) i = 0 := by
  obtain ⟨x, hx, hv⟩ := h
  have hm := D.project_valence3 hx a i
  rw [hv, add_zero] at hm
  have hh : D.mass a i (a e) = D.valence a i := by
    rcases D.mass_full (neg_vec3 x hx) hm e he with h' | h' <;> simp [h', hm]
  have := D.project_valence3 (D.mem_live.mp he).2 a i
  omega

theorem Solution.mixed3_mass (ha : D.Solution a) (hn : ¬D.Pure3 a i)
    (hi : 10 ≤ D.valence a i) {x : Vec2 3} (hx : x ≠ 0) :
    D.mass a i x ≤ D.valence a i - 5 := by
  have hv := D.project_valence3 hx a i
  have h0 : D.valence (project x a) i ≠ 0 := fun h => hn ⟨x, hx, h⟩
  have h1 := (ha.projected x).valence_ne_one i
  by_contra! h
  have hs : D.valence a i + D.valence (project x a) i ≤ 12 - 1 :=
    ha.projection_small (det x) (show D.valence (project x a) i < 5 by omega)
  omega

theorem Solution.mixed3_J (ha : D.Solution a) (hn : ¬D.Pure3 a i)
    (hi : 0 < D.valence a i) : 6 ≤ D.J a i := by
  by_cases hs : D.valence a i ≤ 9
  · exact D.J_low neg_vec3 hi hs
  have ho := D.opposite_bound (a := a) (i := i) (m := D.valence a i - 5)
    fun _ he => ha.mixed3_mass hn (by omega) (D.mem_live.mp he).2
  have hb := ha.valence_bound i
  have ht : D.valence a i = 10 ∨ D.valence a i = 11 := by omega
  unfold J
  rcases ht with ht | ht <;> rw [ht] at ho ⊢ <;> omega

end Vector
end
end TorsionRealization.Small.Diagram
