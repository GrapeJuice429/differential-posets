import SpreadTable
import MarkedParity

/-! # The parity obstruction on a live coordinate of order four -/
open TorsionRealization Table64 Matrix
open scoped Classical
noncomputable section
namespace TorsionRealization.Checks.Parity

theorem four_is_live :
    ∃ L : Layout plane, OnRanks L.sizes L ∧
      ∃ e : Cok L.Cᵀ ≃+ (ZMod 4 × ZMod 2),
      (∀ i, e (cls L.C i) = tag i) ∧
      (∀ i, ((Small.ofPrefix L.toPrefix).line i).card ≤ 2) ∧
      (∀ w : V → ℤ, (∀ i, (w i : ZMod 4) = (e (cls L.C i)).1) →
        Even (∑ i, w i) ∧ Even (w ⬝ᵥ w)) := by
  obtain ⟨L,_,_,⟨_,M,_,_,id,_,_,_,⟨e,he⟩,_⟩,_⟩ := five_examples
  obtain rfl := id rfl rfl
  refine ⟨M,M.on_sizes,e,he,?_⟩
  have small (v : V) : ((Small.ofPrefix M.toPrefix).line v).card ≤ 2 := by
    rw [Small.Diagram.line_card]
    have eq : (Small.ofPrefix M.toPrefix).toStars.deg v = plane.deg v := by
      apply hits.congr
      intro p
      rw [Small.mem_star_iff]
      simp [Stars.D,incidence]
    rw [eq]
    exact Graph.deg_bound plane.positive plane.points v
  refine ⟨small,?_⟩
  intro w hw
  exact (Small.canonical_solution M.toPrefix).even_lift small (by decide : 4 ∣ 4)
    ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom) w hw

end TorsionRealization.Checks.Parity
end
