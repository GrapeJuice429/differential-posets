import EightTemplate

/-! # The three common schedules and critical ranks in the ordinary orders -/
open TorsionRealization TorsionRealization.Eight TorsionRealization.Eight.Chen
open Differential Matrix Binary Graph
noncomputable section
namespace TorsionRealization.Checks.Threshold

variable {P : Type} [Fintype P] [DecidableEq P]
def Occurrence (D : Plan 8 P) (t g k : ℕ) : Prop :=
  ∃ (L : Layout (stars D.positive D.points)),
    Copies D L ∧ ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary 8 sizes X)
      (a : P ≃ Fin (sizes 1)) (b : Line P ≃ Fin (sizes 2)) (c : L.Top ≃ Fin (sizes 3)),
      (∀ i j, upZ o 1 (b i) (a j) = (stars D.positive D.points).D i j) ∧
      (∀ i j, upZ o 2 (c i) (b j) = L.C i j) ∧
      Nat.card (TorCok (upZ o 2)) = t ∧
      pRank 2 (TorCok (upZ o 2 * (upZ o 2)ᵀ)) = g ∧
      pRank 2 (TorCok (criticalMatrix 8 (upZ o 2))) = k

theorem same_schedule_actual :
    Occurrence directed 1 0 171 ∧ Occurrence allEight 2 2 173 ∧ Occurrence seven 2 1 172 := by
  obtain ⟨⟨L,c,h,u,_⟩,⟨M,d,_,a⟩,⟨N,e,_,b⟩⟩ := common_template
  refine ⟨?_,?_,?_⟩
  · obtain ⟨X,po,o,j,v,w,h1,h2,_,⟨f⟩,_⟩ := h.upZ
    have tu : Subsingleton (TorCok (upZ o 2)) := ⟨fun _ _ => f.injective (u.elim _ _)⟩
    have gu := (ordinary_prefix o).gram_subsingleton tu
    refine ⟨L,c,X,po,o,j,v,w,h1,h2,?_,Eight.rank_zero,by rw [critical,Eight.rank_zero]⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨tu,inferInstance⟩
  · obtain ⟨X,po,o,j,v,w,_,h1,h2,_,⟨u⟩,⟨f⟩⟩ := a
    let q := u.trans (RankOne.planeMark 2 (by decide) 0)
    letI := torCok_finite (upZ o 2 * (upZ o 2)ᵀ)
    refine ⟨M,d,X,po,o,j,v,w,h1,h2,?_,rank_two f.toAddEquiv,by rw [critical,rank_two f.toAddEquiv]⟩
    rw [Nat.card_congr q.toEquiv,Nat.card_eq_fintype_card,ZMod.card]
  · obtain ⟨X,po,o,j,v,w,_,h1,h2,_,⟨u⟩,⟨f⟩⟩ := b
    let q := u.trans (squareCyclicMark 2 (by decide))
    letI := torCok_finite (upZ o 2 * (upZ o 2)ᵀ)
    refine ⟨N,e,X,po,o,j,v,w,h1,h2,?_,rank_one f.toAddEquiv,by rw [critical,rank_one f.toAddEquiv]⟩
    rw [Nat.card_congr q.toEquiv,Nat.card_eq_fintype_card,ZMod.card]

end TorsionRealization.Checks.Threshold
end
