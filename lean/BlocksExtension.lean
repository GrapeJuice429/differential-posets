import BlocksPrefix

/-!
# Infinite extension with specified integral matrices in ranks 1 and 2

We use explicit identifications at the joins so that the finite vertices
keep the same names in the order, including at the modified star.
-/
open Differential Differential.Splice Differential.Chain
open Matrix
namespace TorsionRealization
noncomputable section

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
variable {r : ℕ} {D : Matrix V P ℤ} {C : Matrix B V ℤ}

/-- The two matrices occur as consecutive up maps, under the *same*
enumeration of their shared rank. The tail has reflection rank sizes. -/
def Occurs (r : ℕ) (D : Matrix V P ℤ) (C : Matrix B V ℤ) : Prop :=
  ∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
    (a : P ≃ Fin (p 1)) (b : V ≃ Fin (p 2)) (c : B ≃ Fin (p 3)),
    (∀ i j, o.incidence 1 (b i) (a j) = D i j) ∧
    (∀ i j, o.incidence 2 (c i) (b j) = C i j) ∧
    (∀ n, p (n+4) = p (n+2) + r * p (n+3))

namespace Prefix
variable [DecidableEq P] [DecidableEq V] [DecidableEq B] (h : Prefix r D C)

def stage1 : Slice := Chain.attach (Nat.cast_pos.mpr h.pos) bottom
  (fun (_ : P) _ => 1) (fun _ _ => Or.inr rfl) h.bottomRel

def stage2 : Slice := Chain.attach (Nat.cast_pos.mpr h.pos) h.stage1
  (ratInc D) h.lines h.firstRel

def stage3 : Slice := Chain.attach (Nat.cast_pos.mpr h.pos) h.stage2
  (ratInc C) h.blocks h.secondRel

def stage : ℕ → Slice
  | 0 => bottom
  | 1 => h.stage1
  | 2 => h.stage2
  | n + 3 => (Reflection.extend h.pos)^[n] h.stage3

lemma roll (n : ℕ) : h.stage (n+4) = Reflection.extend h.pos (h.stage (n+3)) :=
  Function.iterate_succ_apply' _ _ _

structure Join (r : ℕ) (s t : Slice) where
  port : s.X ≃ t.Y
  rows : Rows t.M
  step : Step (r : ℚ) s.M (fun w x => t.M w (port x))

def link : ∀ n, Join r (h.stage n) (h.stage (n+1))
  | 0 => ⟨Equiv.refl _, fun _ => ⟨(0 : Fin 1), rfl⟩, h.bottomRel⟩
  | 1 => ⟨Equiv.refl _, h.lines_nonempty, h.firstRel⟩
  | 2 => ⟨Equiv.refl _, h.blocks_nonempty, h.secondRel⟩
  | n+3 => by
    rw [h.roll n]
    exact ⟨Equiv.refl _, Reflection.rows _ _, Reflection.step _ _⟩

def ranks (n : ℕ) := size (h.stage n)

lemma ranks_roll (n) : h.ranks (n+4) = h.ranks (n+2) + r * h.ranks (n+3) := by
  unfold ranks
  rw [h.roll, Reflection.size_extend, ← Fintype.card_congr (h.link (n+2)).port]
  rfl

def diagram : Incidence.Matrices h.ranks :=
  fun n i j => (h.stage (n+1)).M (label h.stage (n+1) i) ((h.link n).port (label h.stage n j))

lemma bits (n) : Binary (h.diagram n) := fun _ _ => (h.stage _).binary _ _

lemma predecessors (n) : Rows (h.diagram n) := by
  intro i
  obtain ⟨j,hj⟩ := (h.link n).rows (label h.stage _ i)
  refine ⟨(label h.stage n).symm ((h.link n).port.symm j), ?_⟩
  simpa [diagram] using hj

lemma at_level (n) (i j : Fin (h.ranks n)) :
    (∑ w, h.diagram n w i * h.diagram n w j) =
      (∑ v, (h.stage n).M (label h.stage n i) v * (h.stage n).M (label h.stage n j) v)
         + if i = j then (r : ℚ) else 0 := by
  have hh := (h.link n).step (label h.stage n i) (label h.stage n j)
  simp only [Equiv.apply_eq_iff_eq] at hh
  exact ((label h.stage (n+1)).sum_comp (fun w =>
    (h.stage (n+1)).M w ((h.link n).port (label h.stage n i)) *
    (h.stage (n+1)).M w ((h.link n).port (label h.stage n j)))).trans hh

lemma at_bottom : Bottom (r : ℚ) (h.diagram 0) := by
  intro i j
  letI : IsEmpty (h.stage 0).Y := inferInstanceAs (IsEmpty (Fin 0))
  rw [h.at_level, Fintype.sum_empty, zero_add]

lemma at_next (n) : Step (r : ℚ) (h.diagram n) (h.diagram (n+1)) := by
  intro i j
  rw [h.at_level]
  congr 1
  exact (((label h.stage n).trans (h.link n).port).sum_comp
    (fun z => (h.stage (n+1)).M (label h.stage (n+1) i) z *
      (h.stage (n+1)).M (label h.stage (n+1) j) z)).symm

def order : Ordinary r h.ranks (Vertex h.diagram) :=
  of_matrices h.pos (Fintype.card_fin 1) h.diagram h.bits h.predecessors h.at_bottom h.at_next

lemma entries (n i j) : h.order.incidence n i j = h.diagram n i j := by
  classical
  change (if (⟨n,j⟩ : Vertex h.diagram) ⋖ ⟨n+1,i⟩ then (1 : ℚ) else 0) = _
  rw [Vertex.entry_cover]
  rcases h.bits n i j with hz|ho
  · simp [hz]
  · simp [ho]

lemma unlabel (n : ℕ) (i : (h.stage (n+1)).X) (j : (h.stage n).X) :
    h.order.incidence n ((label h.stage (n+1)).symm i) ((label h.stage n).symm j) =
      (h.stage (n+1)).M i ((h.link n).port j) := by
  rw [h.entries, diagram, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include h in
/-- The finite data are realized in one infinite order, with the given labels. -/
theorem occurs : Occurs r D C := by
  refine ⟨h.ranks, Vertex h.diagram, inferInstance, h.order, (label h.stage 1).symm,
    (label h.stage 2).symm, (label h.stage 3).symm, ?_, ?_, h.ranks_roll⟩
  · exact fun i j => h.unlabel 1 i j
  · exact fun i j => h.unlabel 2 i j

end Prefix
end
end TorsionRealization
