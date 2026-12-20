import BinaryLocal

/-!
# Gluing the binary stars of the complete graph

The slots at a point are edges to designated neighbors. A slot is marked
when it is to lie in a replaced quartet. A one-sided designation leaves a
singleton at the edge, so one such slot can kill a whole local generator.
-/
namespace TorsionRealization.Binary
open Finset Graph
open scoped Classical
noncomputable section

variable {r : ℕ} {P : Type} [Fintype P] [DecidableEq P]

/-- Replication at a designated slot, and an upper bound elsewhere. -/
def load (S M : Finset P) (q : P) :=
  if q ∈ S then S.card - 1 - (if q ∈ M then 2 else 0) else 1 + S.card / 2

def Balanced (r : ℕ) (slots marks : P → Finset P) : Prop :=
  ∀ p q, p ≠ q →
    if q ∈ slots p ∧ p ∈ slots q then
      load (slots p) (marks p) q + load (slots q) (marks q) p = r + 2
    else load (slots p) (marks p) q + load (slots q) (marks q) p < r + 2

structure Plan (r : ℕ) (P : Type) [Fintype P] [DecidableEq P] where
  positive : 0 < r
  points : Fintype.card P = r
  slots : P → Finset P
  marks : P → Finset P
  save : P → ℕ
  live : Finset P
  noLoop : ∀ p, p ∉ slots p
  inside : ∀ p, marks p ⊆ slots p
  build : ∀ p, Template r (slots p).card (marks p).card (save p)
  balance : Balanced r slots marks
  supported : ∀ p ∈ live, (slots p).Nonempty
  reciprocal : ∀ p ∈ live, ∀ q ∈ slots p, q ∈ live ∧ p ∈ slots q
  deficient : ∀ p ∉ live, (slots p).Nonempty → ∃ q ∈ slots p, p ∉ slots q
  connected : ∀ {A : Type} (a : P → A),
    (∀ p ∈ live, ∀ q ∈ slots p, a p = a q) → ∀ p ∈ live, ∀ q ∈ live, a p = a q

  /-- A concrete schedule can be retained when the example specifies
  a single block template, beyond the abstract numerical conditions. -/
  schedule : Option (∀ p, {F : Finset (Finset (Line P)) //
    Local (fan p) ((slots p).image (edge p)) ((marks p).image (edge p)) F ∧ saving F = save p}) := none

omit [DecidableEq P] in
lemma fan_cases {p : P} {i} (hi : i ∈ fan p) : i = tip p ∨ ∃ q, edge p q = i := by
  simpa only [fan,mem_insert,mem_image,mem_univ,true_and] using hi

namespace Plan
variable (D : Plan r P)

def S (p : P) := (D.slots p).image (edge p)
def M (p : P) := (D.marks p).image (edge p)

@[simp] lemma slot_edge {p q} : edge p q ∈ D.S p ↔ q ∈ D.slots p := by
  simp [S, (edge_inj p).eq_iff]

@[simp] lemma mark_edge {p q} : edge p q ∈ D.M p ↔ q ∈ D.marks p := by
  simp [M, (edge_inj p).eq_iff]

@[simp] lemma slot_tip {p q} : tip q ∉ D.S p := by simp [S,tip,edge]

@[simp] lemma S_size (p) : (D.S p).card = (D.slots p).card :=
  card_image_of_injective _ (edge_inj p)

@[simp] lemma M_size (p) : (D.M p).card = (D.marks p).card :=
  card_image_of_injective _ (edge_inj p)

lemma S_sub (p) : D.S p ⊆ fan p := by
  intro i hi
  obtain ⟨q,_,rfl⟩ := mem_image.mp hi
  simp

lemma M_sub (p) : D.M p ⊆ D.S p := image_mono _ (D.inside p)

lemma slots_lt (p) : (D.slots p).card < r := by
  have e := card_lt_card (show D.slots p ⊂ univ from
    ⟨subset_univ _,fun h => D.noLoop p (h (mem_univ p))⟩)
  rwa [card_univ,D.points] at e

lemma exists_local (p : P) :
    ∃ F, Local (fan p) (D.S p) (D.M p) F ∧ saving F = D.save p :=
  D.build p (D.M_sub p) (D.S_sub p) (by rw [size,D.points]) (D.S_size p) (D.M_size p)

def selectedBlocks (p : P) :
    {F : Finset (Finset (Line P)) // Local (fan p) (D.S p) (D.M p) F ∧ saving F = D.save p} :=
  match D.schedule with
  | some f => f p
  | none => ⟨Classical.choose (D.exists_local p),Classical.choose_spec (D.exists_local p)⟩

def blocks (p : P) := (D.selectedBlocks p).val

lemma local_blocks (p) : Local (fan p) (D.S p) (D.M p) (D.blocks p) :=
  (D.selectedBlocks p).property.1

lemma saving_eq (p) : saving (D.blocks p) = D.save p :=
  (D.selectedBlocks p).property.2

lemma exact_load {p q} (hq : q ∈ D.slots p) :
    reps (D.blocks p) (edge p q) = load (D.slots p) (D.marks p) q := by
  have e := (D.local_blocks p).slot _ ((D.slot_edge).mpr hq)
  simp only [D.S_size, D.mark_edge] at e
  rw [load,if_pos hq]
  split <;> split at e <;> first | contradiction | omega

lemma low_load {p i} (hi : i ∈ fan p) (h : i ∉ D.S p) :
    reps (D.blocks p) i ≤ 1 + (D.slots p).card / 2 := by
  rw [← D.S_size]
  exact (D.local_blocks p).out _ hi h

lemma load_le (p q : P) :
    reps (D.blocks p) (edge p q) ≤ load (D.slots p) (D.marks p) q := by
  by_cases h : q ∈ D.slots p
  · exact (D.exact_load h).le
  rw [load,if_neg h]
  exact D.low_load (by simp) (by simpa using h)

lemma sum_edge {p q} (ne : p ≠ q) :
    ∑ x, reps (D.blocks x) (edge p q) =
      reps (D.blocks p) (edge p q) + reps (D.blocks q) (edge q p) := by
  rw [← sum_subset (subset_univ ({p,q} : Finset P)),sum_pair ne, swap q p]
  intro x _ hx
  exact (D.local_blocks x).parts.off (by simpa using hx)

lemma saturated {p q} (hq : q ∈ D.slots p) (hp : p ∈ D.slots q) :
    ∑ x, reps (D.blocks x) (edge p q) = r + 2 := by
  have ne : p ≠ q := by rintro rfl; exact D.noLoop _ hq
  rw [D.sum_edge ne,D.exact_load hq,D.exact_load hp]
  have h := D.balance p q ne
  rwa [if_pos ⟨hq,hp⟩] at h

lemma short {p q} (ne : p ≠ q) (h : ¬(q ∈ D.slots p ∧ p ∈ D.slots q)) :
    ∑ x, reps (D.blocks x) (edge p q) < r + 2 := by
  have b := D.balance p q ne
  rw [if_neg h] at b
  rw [D.sum_edge ne]
  exact (Nat.add_le_add (D.load_le _ _) (D.load_le _ _)).trans_lt b

lemma private_short {p i} (hi : i ∈ fan p) (out : i ∉ D.S p)
    (only : ∀ q, i ∈ fan q → q = p) : ∑ x, reps (D.blocks x) i < r + 1 := by
  rw [sum_eq_single_of_mem p (mem_univ p) (fun q _ hn => (D.local_blocks q).parts.off
    (fun h => hn (only q h)))]
  have := D.low_load hi out
  have := D.slots_lt p
  omega

lemma tip_short (p) : ∑ x, reps (D.blocks x) (tip p) < r + 1 :=
  D.private_short (p := p) (by simp) D.slot_tip (by simp)

lemma loop_short (p) : ∑ x, reps (D.blocks x) (edge p p) < r + 1 :=
  D.private_short (p := p) (by simp) (by simpa using D.noLoop p) (by simp)

def layout : Layout (stars D.positive D.points) where
  family := D.blocks
  partitions p := (D.local_blocks p).parts
  capacity i := by
    refine cases_line i (C := fun v => ∑ p, reps (D.blocks p) v ≤
      r + (stars D.positive D.points).deg v) ?_ ?_
    · intro p q
      by_cases ne : p = q
      · subst q
        rw [edge_deg]
        simpa using (D.loop_short p).le
      rw [edge_deg_ne _ _ ne]
      by_cases h : q ∈ D.slots p ∧ p ∈ D.slots q
      · exact (D.saturated h.1 h.2).le
      exact (D.short ne h).le
    · intro p
      rw [tip_deg]
      exact (D.tip_short p).le

lemma deficit {p i} (hi : i ∈ fan p) (out : i ∉ D.S p) : 0 < D.layout.extra i := by
  apply D.layout.extra_pos
  rcases fan_cases hi with rfl | he
  · rw [tip_deg]
    exact D.tip_short p
  obtain ⟨q,rfl⟩ := he
  by_cases e : p = q
  · subst q
    rw [edge_deg]
    simpa [layout] using D.loop_short p
  rw [edge_deg_ne _ _ e]
  exact D.short e (fun h => out (D.slot_edge.mpr h.1))

lemma complete {p q} (hp : p ∈ D.live) (hq : q ∈ D.slots p) :
    D.layout.extra (edge p q) = 0 := by
  have ne : p ≠ q := by rintro rfl; exact D.noLoop _ hq
  rw [Layout.extra, edge_deg_ne _ _ ne]
  exact Nat.sub_eq_zero_of_le (D.saturated hq (D.reciprocal _ hp _ hq).2).ge

end Plan
end
end TorsionRealization.Binary
