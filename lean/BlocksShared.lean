import BlocksMove

/-!
# The same rank sizes, first two maps and upper Gram matrix

A change of local blocks at one point is tracked by a permutation
supported on its star. The singleton rows are recorded separately and
are unchanged. The resulting ordinary posets share one rank function.
-/
namespace TorsionRealization
open Finset Matrix Differential Differential.Chain
open scoped Classical
noncomputable section
variable {P V : Type} [Fintype P] [Fintype V] {r : ℕ} {S : Stars r P V}

/-- Labels on the first four ranks in an ordinary differential poset
with prescribed rank sizes p. -/
def OnRanks (p : ℕ → ℕ) (L : Layout S) : Prop :=
  ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
    (a : P ≃ Fin (p 1)) (b : V ≃ Fin (p 2)) (c : L.Top ≃ Fin (p 3)),
    (∀ i j, o.incidence 0 i j = 1) ∧
    (∀ i j, o.incidence 1 (b i) (a j) = S.D i j) ∧
    (∀ i j, o.incidence 2 (c i) (b j) = L.C i j) ∧
    (∀ n, p (n+4) = p (n+2) + r * p (n+3))

namespace Layout
variable (L M : Layout S)

def sizes := L.toPrefix.ranks

theorem on_sizes : OnRanks L.sizes L := by
  let h := L.toPrefix
  refine ⟨Vertex h.diagram,inferInstance,h.order,(label h.stage 1).symm,
    (label h.stage 2).symm, (label h.stage 3).symm, ?_, ?_, ?_, h.ranks_roll⟩
  · intro i j
    exact h.entries 0 i j
  · exact fun i j => h.unlabel 1 i j
  · exact fun i j => h.unlabel 2 i j

theorem same_gram : L.Cᵀ * L.C = M.Cᵀ * M.C := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact (L.gram i j).trans (M.gram i j).symm

lemma same_sizes (eq : Fintype.card L.Top = Fintype.card M.Top) : L.sizes = M.sizes := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => exact eq
    | n+4 =>
      have roll (A : Layout S) : A.sizes (n+4) = A.sizes (n+2) + r * A.sizes (n+3) :=
        A.toPrefix.ranks_roll n
      rw [roll,roll M, ih _ (by omega : n+2 < n+4),ih _ (by omega : n+3 < n+4)]

end Layout

/-- Only the incidences in local blocks at p may change. -/
structure OneStar (p : P) (L M : Layout S) : Prop where
  same : ∀ q, q ≠ p → M.family q = L.family q
  changed : ∃ σ : Equiv.Perm V, (∀ v ∉ S.star p, σ v = v) ∧
    M.family p = rename σ (L.family p)
  singleton : M.extra = L.extra

namespace OneStar
variable {p : P} {L M : Layout S} (u : OneStar p L M)
include u

lemma count (q : P) : (L.family q).card = (M.family q).card := by
  by_cases e : q = p
  · obtain ⟨σ,_,h⟩ := u.changed
    rw [e,h,rename,card_image_of_injective _ (Finset.image_injective σ.injective)]
  rw [u.same _ e]

lemma rank_three : Fintype.card L.Top = Fintype.card M.Top := by
  simp only [Layout.Top,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe,
    Fintype.card_fin,u.singleton,u.count]

theorem sizes : L.sizes = M.sizes := L.same_sizes M u.rank_three

theorem occurs : OnRanks L.sizes M := by rw [u.sizes]; exact M.on_sizes

end OneStar
end
end TorsionRealization
