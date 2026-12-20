import WiringSync

/-!
# Ordinary and exceptional vertices in the global network
-/
namespace TorsionRealization.Wiring
open Finset Graph Round Special
open scoped Classical
noncomputable section
variable {n y t r d : ℕ} {S A : Type} [AddCommGroup A] [Fintype A] [Fintype S] [NeZero n]
  {Q : Requests A S} {b : Batches n t A} (D : Supply Q b y)

private def enumeration (P U S : Type) [Fintype P] [Fintype U] [Fintype S] (κ : U → S) :
    Fintype (Vtx κ P) := inferInstance

instance vertex_fintype : Fintype (Vertex Q n) := enumeration _ _ _ _

structure Shape (Q : Requests A S) (n r : ℕ) [NeZero n] : Prop where
  positive : 0 < r
  card : Fintype.card (Point n) + Fintype.card (Site Q) = r
  odd : Odd n

namespace Shape

variable (B : Shape Q n r)

def base (B : Shape Q n r) : Stars r (Point n ⊕ Site Q) (Vertex Q n) :=
  plan (group Q) (onto_group Q) B.positive B.card

omit [Fintype A] in
@[simp] lemma star_eq (i) : B.base.star i = star (group Q) i := rfl

omit [Fintype A] in
lemma group_degree (s : S × Bool) : B.base.deg (.inr (.inr (.inl s))) =
    if Q.exceptional s.1 then 3 else 1 :=
  (hub_degree _ _ B.positive B.card s).trans (size_group Q s)

lemma high {v : Vertex Q n} (hv : D.tags v = .apex) :
    B.base.deg v = 3 ∧ D.label v ≠ 0 := by
  obtain ⟨s,rfl,h⟩ := (D.apex_iff v).mp hv
  rw [B.group_degree,if_pos h]
  exact ⟨rfl,by simp only [Supply.label,Supply.ink,if_pos h]; exact Q.nz s.1⟩

lemma low {v : Vertex Q n} (hv : D.tags v ≠ .apex) : B.base.deg v ≤ 2 := by
  rcases v with (l|⟨p,u⟩|s|w)
  · refine cases_line l (C := fun z => B.base.deg (.inl z) ≤ 2) ?_ ?_
    · intro p q
      rw [base,edge_degree]
      by_cases h : p = q
      · simp [h]
      exact (@card_pair _ p q (fun x z => Classical.propDecidable (x = z)) h).le
    · intro p
      rw [base,tip_degree]
      decide
  · exact (cross_degree _ _ B.positive B.card p u).le
  · rw [B.group_degree,if_neg (fun k => hv (by simp [Supply.tags,k]))]
    decide
  · exact link_degree _ _ B.positive B.card _

lemma active {v : Vertex Q n} (hv : D.tags v ≠ .apex) (nz : D.label v ≠ 0) :
    B.base.deg v = 2 := by
  rcases v with (l|⟨p,u⟩|s|w)
  · refine cases_line l (C := fun z => D.label (.inl z) ≠ 0 → B.base.deg (.inl z) = 2)
      ?_ ?_ nz
    · intro p q h
      have ne : p ≠ q := fun e => h (e ▸ D.loop _ _)
      rw [base,edge_degree]
      exact @card_pair _ p q (fun x z => Classical.propDecidable (x = z)) ne
    · intro p h
      exact (h (D.endpt _ p)).elim
  · exact cross_degree _ _ B.positive B.card p u
  · exact (nz (if_neg (fun k => hv (by simp [Supply.tags,k])))).elim
  · exact (nz rfl).elim

end Shape

abbrev Rows (Q : Requests A S) (n : ℕ) := Point n ⊕ Site Q → Finset (Finset (Vertex Q n))

/-- Local partitions in the original network, before selecting a quotient. -/
structure Sheets (B : Shape Q n r) (d : ℕ) (F : Rows Q n) : Prop where
  core : ∀ p : Point n, Core.Local r (B.base.star (.inl p)) D.label (F (.inl p))
  site : ∀ u : Site Q, Special.Local d r (B.base.star (.inr u)) D.tags (F (.inr u))

end
end TorsionRealization.Wiring
