import SmallTernaryBounds

/-!
# At most one independent ternary solution at twelve

A pure point of high valence must have many nonpure neighbors, because
projection along a shared active line cannot vanish at two points. Counting
all the neighbors, including those on nonpair lines, lets us use the
quadratic bound even at valence eleven.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  {D : Diagram 12 P V B} {a : V → Vec2 3} {i j : P}

theorem Solution.high_pure3 (ha : D.Solution a) (hn : a ≠ 0) :
    ∃ i, 10 ≤ D.valence a i ∧ D.Pure3 a i := by
  by_contra! h
  have hpos (i : P) (hi : 0 < D.valence a i) : 6 ≤ D.J a i := by
    by_cases hs : 10 ≤ D.valence a i
    · exact ha.mixed3_J (h i hs) hi
    · exact D.J_low neg_vec3 hi (by omega)
  have hle (i : P) : 0 ≤ D.J a i := by
    by_cases hi : D.valence a i = 0
    · exact (D.J_unused neg_vec3 hi).ge
    · exact le_trans (by decide : (0 : ℤ) ≤ 6) (hpos i (by omega))
  obtain ⟨i, hi⟩ := D.has_label hn
  have hh := single_le_sum (f := fun i => D.J a i) (fun i _ => hle i) (mem_univ i)
  have ht := (hpos i hi).trans (hh.trans ha.J_sum)
  omega

theorem Solution.pure3_neighbor (ha : D.Solution a)
    (hind : ∀ x : Vec2 3, x ≠ 0 → project x a ≠ 0)
    (hi : D.Pure3 a i) (hj : j ∈ D.neighbors a i) : ¬D.Pure3 a j := by
  intro hp
  obtain ⟨e, he, hji, hje⟩ := D.mem_neighbors.mp hj
  have he' := (D.mem_live.mp he).2
  have hf := D.mem_live.mpr ⟨D.mem_line.mp hje, he'⟩
  exact hji ((ha.projected (a e)).ternary_zero_unique (by decide)
    (hind _ he') (hp.orient hf) (hi.orient he))

theorem Solution.ternary_dependent (ha : D.Solution a) (hn : a ≠ 0)
    (hind : ∀ x : Vec2 3, x ≠ 0 → project x a ≠ 0) : False := by
  obtain ⟨i, hi, hp⟩ := ha.high_pure3 hn
  let S := D.neighbors a i
  have hs : S ⊆ univ.erase i := fun _ hj => mem_erase.mpr
    ⟨fun he => D.self_notMem_neighbors a i (show i ∈ S by rw [← he]; exact hj), mem_univ _⟩
  have hbound (j : P) (hj : j ∈ univ.erase i) :
      (-20 : ℤ) + (if j ∈ S then 26 else 0) ≤ D.J a j := by
    split
    · next h =>
      exact ha.mixed3_J (ha.pure3_neighbor hind hp h) (D.neighbor_used h)
    · next h =>
      have hj' : D.valence a j ≤ 10 := by
        by_contra! ht
        have hv : D.valence a j = 11 := by have := ha.valence_bound j; omega
        have hji := (mem_erase.mp hj).1
        obtain ⟨e, he, hl⟩ := ha.maximal_pair hv hji
        exact h (D.mem_neighbors.mpr
          ⟨e, D.mem_live.mpr ⟨D.mem_line.mp (by rw [hl]; simp), he⟩, hji, by rw [hl]; simp⟩)
      exact D.J_ten neg_vec3 hj'
  have hsum := sum_le_sum hbound
  have hS : (univ.erase i).filter (fun j => j ∈ S) = S := by
    ext j
    rw [mem_filter]
    exact ⟨And.right, fun hj => ⟨hs hj, hj⟩⟩
  rw [sum_add_distrib, ← sum_filter, hS, sum_const, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, D.points, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have ht := ha.J_sum
  rw [← sum_erase_add _ _ (mem_univ i)] at ht
  have hle : D.valence a i ≤ S.card := ha.neighbors_lower i
  have hv := ha.valence_bound i
  by_cases h10 : D.valence a i ≤ 10
  · have := D.J_ten neg_vec3 h10
    omega
  · have := D.J_eleven neg_vec3 (show D.valence a i = 11 by omega)
    omega

theorem Solution.ternary_unique {a b : V → ZMod 3} (ha : D.Solution a) (hb : D.Solution b)
    (hna : a ≠ 0) (hnb : b ≠ 0) : a = b ∨ a = -b := by
  by_contra h
  exact (ha.prod hb).ternary_dependent
    (fun hz => hna (funext fun e => congrArg Prod.fst (congrFun hz e)))
    (fun _ hx => det3_independent hna hnb h hx)

end
end TorsionRealization.Small.Diagram
