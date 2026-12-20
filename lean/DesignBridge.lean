import DesignDouble

/-!
# Gluing two clique transformers over the common image

The left and right private sets of vertices are disjoint. The connecting
graph occupies only the shared set. The proof tracks all three supports
so no pair is counted twice at a gluing step.
-/
namespace TorsionRealization.Design
open scoped Classical
noncomputable section

variable {V I : Type} {d : ℕ}

structure Bridge (d : ℕ) (P Q : V → Prop) (R B : V → V → Prop) where
  mid : V → V → Prop
  ends : ∀ x y, R x y → P x ∧ P y
  common : ∀ x y, B x y → Q x ∧ Q y
  support : ∀ x y, mid x y → Touch P (fun t => P t ∨ Q t) x y
  avoids : ∀ x y, R x y → mid x y → False
  fromRoot : Has d (fun x y => R x y ∨ mid x y)
  fromBase : Has d (fun x y => B x y ∨ mid x y)

namespace Bridge

variable {P Q D : V → Prop} {R B F : V → V → Prop}
  (l : Bridge d P Q R B) (r : Bridge d D Q F B)

lemma contains_root {x y} (h : R x y ∨ l.mid x y) : P x ∨ P y := by
  rcases h with h|h
  · exact Or.inl (l.ends _ _ h).1
  · exact (l.support _ _ h).imp And.left And.left

lemma outer {x y} (h : B x y ∨ l.mid x y) : (P x ∨ Q x) ∧ (P y ∨ Q y) := by
  rcases h with h|h
  · exact ⟨.inr (l.common _ _ h).1,.inr (l.common _ _ h).2⟩
  rcases l.support _ _ h with ⟨a,b⟩|⟨b,a⟩
  · exact ⟨.inl a,b⟩
  · exact ⟨a,.inl b⟩

lemma root_disjoint (a : Apart P D) (b : Apart P Q) {x y}
    (h : R x y ∨ l.mid x y) (k : B x y ∨ r.mid x y) : False := by
  obtain ⟨i,j⟩ := r.outer k
  rcases l.contains_root h with e|e
  · exact i.elim (a x e) (b x e)
  exact j.elim (a y e) (b y e)

lemma extra (a : Apart P Q) (h : Has d R) :
    Has d (fun x y => R x y ∨ (B x y ∨ l.mid x y)) :=
  h.join l.fromBase fun x y i k => k.elim
    (fun j => a x (l.ends _ _ i).1 (l.common _ _ j).1) (l.avoids x y i)

variable [Fintype V] {S : I → I → Prop} {e : I ↪ V}

/-- The graph R is absorbed by comparison to the decomposable graph F. -/
theorem absorb (l : Bridge d P Q (along e S) B) (r : Bridge d D Q F B)
    (pd : Apart P D) (pq : Apart P Q) (dq : Apart D Q) (hf : Has d F) :
    Nonempty (Absorber d S) := by
  have before := l.fromRoot.join (r.extra dq hf) (by
    intro x y a b
    rcases b with b|b
    · exact (l.contains_root a).elim (fun hx => pd x hx (r.ends _ _ b).1)
        (fun hy => pd y hy (r.ends _ _ b).2)
    exact l.root_disjoint r pd pq a b)
  have after := l.fromBase.join r.fromRoot
    (fun _ _ a b => r.root_disjoint l pd.symm dq b a)
  obtain ⟨C,hC,gC⟩ := before
  obtain ⟨U,hU,gU⟩ := after
  refine ⟨⟨V,e,C,U,hC,hU,fun x y h => (gC x y).mpr (.inl (.inl h)),?_⟩⟩
  intro x y
  rw [gC,gU]
  have h₁ := l.avoids x y
  have h₂ (k : along e S x y) (b : B x y ∨ r.mid x y) :=
    l.root_disjoint r pd pq (Or.inl k) b
  have h₃ (k : along e S x y) (f : F x y) := pd x (l.ends x y k).1 (r.ends x y f).1
  tauto

end Bridge
end
end TorsionRealization.Design
