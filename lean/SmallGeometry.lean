import SmallOrdinary
import BlocksRelations
import TorsionModular

/-!
# The incidence geometry used for the small parameters

All point pairs lie on a unique line. Blocks are indexed by the actual upper
vertices. They may contain triangles and need not be contained in stars.
The two incidence counts on a pair of distinct lines agree.
-/

namespace TorsionRealization.Small
noncomputable section
open Matrix Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}

/-- Incidence at the first three nontrivial ranks of any differential poset. -/
structure Diagram (r : ℕ) (P V B : Type) [Fintype P] [Fintype V] [Fintype B]
    extends Stars r P V where
  block : B → Finset V
  replication : ∀ e, hits (fun b => e ∈ block b) = r + toStars.deg e
  together : ∀ {e f : V}, e ≠ f →
    hits (fun b => e ∈ block b ∧ f ∈ block b) = hits (fun i => e ∈ star i ∧ f ∈ star i)

section Extract

variable [DecidableEq P] [DecidableEq V] {D : Matrix V P ℤ} {C : Matrix B V ℤ}

omit [Fintype V] [Fintype B] [DecidableEq V] in
private theorem bit {M : Matrix B V ℤ} (h : Differential.Splice.Binary (ratInc M)) (b : B) (e : V) :
    (if M b e = 1 then (1 : ℤ) else 0) = M b e := by
  have hb : M b e = 0 ∨ M b e = 1 := by
    have h' := h b e
    unfold ratInc at h'
    exact_mod_cast h'
  rcases hb with h' | h' <;> simp [h']

omit [Fintype V] [DecidableEq V] in
private theorem hit_cols {M : Matrix B V ℤ} (h : Differential.Splice.Binary (ratInc M)) (e f : V) :
    (hits (fun b => M b e = 1 ∧ M b f = 1) : ℤ) = ∑ b, M b e * M b f := by
  rw [← incidence_dot (fun b => M b e = 1) (fun b => M b f = 1)]
  apply sum_congr rfl
  intro b _
  have ht (v : V) : @ite ℤ (M b v = 1) (Classical.propDecidable _) 1 0 = M b v := by
    by_cases hv : M b v = 1
    · simp [hv]
    · simpa [hv] using bit h b v
  exact congr_arg₂ (· * ·) (ht e) (ht f)

variable (h : Prefix r D C)

private def extractedStars : Stars r P V where
  positive := h.pos
  points := h.points
  star i := univ.filter fun v => D v i = 1
  size i := by
    have hi := (hit_cols h.lines i i).trans (h.stars i i)
    simp only [and_self, if_true, hits.eq_card] at hi
    omega
  pair i j hij := by
    have hi := (hit_cols h.lines i j).trans (h.stars i j)
    rw [if_neg hij, add_zero] at hi
    simp only [mem_filter, mem_univ, true_and]
    apply hits.eq_one.mp
    exact_mod_cast hi
  covered v := by
    obtain ⟨i, hi⟩ := h.lines_nonempty v
    have he : D v i = 1 := by unfold ratInc at hi; exact_mod_cast hi
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩⟩

/-- Every matrix prefix yields such an incidence geometry. -/
def ofPrefix : Diagram r P V B where
  toStars := extractedStars h
  block b := univ.filter fun v => C b v = 1
  replication e := by
    simp only [mem_filter, mem_univ, true_and, Stars.deg, extractedStars]
    have hD : Differential.Splice.Binary (ratInc Dᵀ) := fun i v => h.lines v i
    have he := (hit_cols h.blocks e e).trans (h.gram e e)
    simp only [and_self, if_true] at he
    have he' := hit_cols hD e e
    simp only [Matrix.transpose_apply, and_self] at he'
    omega
  together := by
    intro e f hef
    simp only [mem_filter, mem_univ, true_and, extractedStars]
    have hD : Differential.Splice.Binary (ratInc Dᵀ) := fun i v => h.lines v i
    have he := (hit_cols h.blocks e f).trans (h.gram e f)
    rw [if_neg hef, add_zero] at he
    exact Nat.cast_injective (R := ℤ) (he.trans (hit_cols hD e f).symm)

@[simp] theorem mem_star_iff (i : P) (e : V) : e ∈ (ofPrefix h).star i ↔ D e i = 1 := by
  simp [ofPrefix, extractedStars]

@[simp] theorem mem_block_iff (b : B) (e : V) : e ∈ (ofPrefix h).block b ↔ C b e = 1 := by
  simp [ofPrefix]

end Extract

variable {A A' : Type*} [AddCommGroup A] [AddCommGroup A']

/-- Active lines of an arbitrary abelian-group labeling. -/
def active (a : V → A) : Finset V := univ.filter fun e => a e ≠ 0

@[simp] theorem mem_active {a : V → A} {e : V} : e ∈ active a ↔ a e ≠ 0 := by
  simp [active]

namespace Diagram
variable (D : Diagram r P V B)

/-- The points on a line. -/
def line (e : V) : Finset P := univ.filter fun i => e ∈ D.star i

/-- The upper covers of a line. -/
def upper (e : V) : Finset B := univ.filter fun b => e ∈ D.block b

/-- Active lines at a point. -/
def live (a : V → A) (i : P) := (D.star i).filter fun e => a e ≠ 0

/-- Valence of a point in the active incidence geometry. -/
def valence (a : V → A) (i : P) : ℕ := (D.live a i).card

/-- Multiplicity of a label among the active lines at a point. -/
def count (a : V → A) (i : P) (x : A) : ℕ := ((D.live a i).filter fun e => a e = x).card

/-- Number of ordered opposite contacts, for labels with no active involutions. -/
def opposite (a : V → A) (i : P) : ℕ := ∑ e ∈ D.live a i, D.count a i (-a e)

/-- Every block sum vanishes. -/
def Solution (a : V → A) : Prop := ∀ b, ∑ e ∈ D.block b, a e = 0

@[simp] theorem mem_line {i : P} {e : V} : i ∈ D.line e ↔ e ∈ D.star i := by
  simp [line]

@[simp] theorem mem_upper {b : B} {e : V} : b ∈ D.upper e ↔ e ∈ D.block b := by
  simp [upper]

@[simp] theorem mem_live {a : V → A} {i : P} {e : V} :
    e ∈ D.live a i ↔ e ∈ D.star i ∧ a e ≠ 0 := mem_filter

theorem line_card (e : V) : (D.line e).card = D.toStars.deg e := hits.eq_card.symm

theorem upper_card (e : V) : (D.upper e).card = r + (D.line e).card := by
  rw [line_card, ← D.replication]
  exact hits.eq_card.symm

theorem line_nonempty (e : V) : (D.line e).Nonempty := D.covered e |>.imp fun _ => D.mem_line.mpr

theorem line_unique {e f : V} (hef : e ≠ f) {i j : P}
    (hi : i ∈ D.line e) (hi' : i ∈ D.line f)
    (hj : j ∈ D.line e) (hj' : j ∈ D.line f) : i = j :=
  D.toStars.common_unique hef (D.mem_line.mp hi) (D.mem_line.mp hi')
    (D.mem_line.mp hj) (D.mem_line.mp hj')

theorem line_inter_size {e f : V} (hef : e ≠ f) :
    (D.line e ∩ D.line f).card ≤ 1 := by
  rw [card_le_one]
  exact fun i hi j hj => D.line_unique hef (mem_inter.mp hi).1 (mem_inter.mp hi).2
    (mem_inter.mp hj).1 (mem_inter.mp hj).2

theorem common {e f : V} (hef : e ≠ f) :
    (D.upper e ∩ D.upper f).card = (D.line e ∩ D.line f).card := by
  have he := D.together hef
  rw [hits.eq_card, hits.eq_card] at he
  have hu : D.upper e ∩ D.upper f = univ.filter (fun b => e ∈ D.block b ∧ f ∈ D.block b) := by
    ext b
    simp
  have hl : D.line e ∩ D.line f = univ.filter (fun i => e ∈ D.star i ∧ f ∈ D.star i) := by
    ext i
    simp
  rwa [hu, hl]

theorem block_unique {e f : V} (hef : e ≠ f) {b c : B}
    (hb : e ∈ D.block b) (hb' : f ∈ D.block b)
    (hc : e ∈ D.block c) (hc' : f ∈ D.block c) : b = c := by
  have h : (D.upper e ∩ D.upper f).card ≤ 1 := (D.common hef).trans_le (D.line_inter_size hef)
  exact card_le_one.mp h b (mem_inter.mpr ⟨D.mem_upper.mpr hb, D.mem_upper.mpr hb'⟩)
    c (mem_inter.mpr ⟨D.mem_upper.mpr hc, D.mem_upper.mpr hc'⟩)

theorem meet_iff {e f : V} (hef : e ≠ f) :
    (∃ b, e ∈ D.block b ∧ f ∈ D.block b) ↔ ∃ i, e ∈ D.star i ∧ f ∈ D.star i := by
  have h : 0 < (D.upper e ∩ D.upper f).card ↔ 0 < (D.line e ∩ D.line f).card :=
    by rw [D.common hef]
  simpa [card_pos, Finset.Nonempty] using h

variable {D} {a : V → A}

theorem Solution.map (ha : D.Solution a) (f : A →+ A') : D.Solution (fun e => f (a e)) := by
  intro b
  rw [← map_sum, ha b, map_zero]

theorem Solution.add (ha : D.Solution a) {a' : V → A} (ha' : D.Solution a') :
    D.Solution (a + a') := by
  intro b
  simp only [Pi.add_apply, Finset.sum_add_distrib, ha b, ha' b, add_zero]

theorem Solution.prod (ha : D.Solution a) {a' : V → A'} (ha' : D.Solution a') :
    D.Solution (fun e => (a e, a' e)) := by
  intro b
  apply Prod.ext
  · change AddMonoidHom.fst A A' (∑ e ∈ D.block b, (a e, a' e)) = 0
    rw [map_sum]
    exact ha b
  · change AddMonoidHom.snd A A' (∑ e ∈ D.block b, (a e, a' e)) = 0
    rw [map_sum]
    exact ha' b

end Diagram

variable [DecidableEq P] [DecidableEq V] {D : Matrix V P ℤ} {C : Matrix B V ℤ}
  (h : Prefix r D C)

theorem solution_iff (a : V → A) : (ofPrefix h).Solution a ↔ Presentation.Rel C a := by
  unfold Diagram.Solution Presentation.Rel
  apply forall_congr'
  intro b
  have he : ∑ e ∈ (ofPrefix h).block b, a e = ∑ e, C b e • a e := by
    change ∑ e ∈ univ.filter (fun e => C b e = 1), a e = _
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    conv => rhs; lhs; rw [← bit h.blocks b e]
    simp [ite_smul]
  rw [he]

theorem solution_kernel_iff (n : ℕ) (a : V → ZMod n) :
    (ofPrefix h).Solution a ↔ a ∈ modKernel n C := by
  rw [solution_iff, LinearMap.mem_ker, funext_iff]
  simp [Presentation.Rel, Matrix.mulVec, dotProduct, zsmul_eq_mul]

theorem canonical_solution : (ofPrefix h).Solution (cls C) :=
  (solution_iff h _).2 (Presentation.canonical C)

end
end TorsionRealization.Small
