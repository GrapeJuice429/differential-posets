import BinaryFamilies
import TorsionCritical

/-!
# All three outcomes at parameter eight on the same rank sizes

Omitting the next neighbor around a directed cycle kills all generators.
The two regular examples have 24 and 21 active edges. The computations
include the critical-group ranks for the actual up maps.
-/
namespace TorsionRealization
open Differential Finset Matrix
noncomputable section

namespace Eight
open Binary

def cycle (i : ZMod 8) := (univ.erase i).erase (i+1)

lemma cycle_size : ∀ i, (cycle i).card = 6 := by decide

def directed : Plan 8 (ZMod 8) where
  positive := by decide
  points := ZMod.card 8
  slots := cycle
  marks _ := ∅
  save _ := saved 8 6 0 0
  live := ∅
  noLoop := by simp [cycle]
  inside _ := empty_subset _
  build i := by
    rw [cycle_size,card_empty]
    exact regular_template (h := 3) (by decide) (by decide)
  balance := regular_balance (h := 3) (by decide) (by decide) cycle_size
  supported := by simp
  reciprocal := by simp
  deficient := by
    intro p _ _
    exact ⟨p-1,(by decide : ∀ i : ZMod 8, i-1 ∈ cycle i) p,by simp [cycle]⟩
  connected := by simp

abbrev sizes := regularRanks 8 3

lemma sizes_eq : sizes 0 = 1 ∧ sizes 1 = 8 ∧ sizes 2 = 44 ∧ sizes 3 = 216 := by
  norm_num [sizes,regularRanks,edgeRanks,reflected,saved]

theorem directed_zero : ZeroOn 8 sizes := by
  apply directed.zero rfl
  change (∑ _ : ZMod 8, saved 8 6 0 0) = _
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul]

theorem matching : Realizes 8 sizes 24 := regular_split (by decide) (by decide)

theorem clique : Realizes 8 sizes 21 := clique_cyclic (by decide) (by decide)

variable {G : Type} [AddCommGroup G]

lemma rank_zero [Subsingleton G] : pRank 2 G = 0 := by
  letI : Unique G := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  letI : Unique ((Fin 0 → ZMod (2 ^ 2)) × (Fin 0 → ZMod 2)) :=
    ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  exact elementary_pRank 2 (s := 0) (t := 0) (G := G) AddEquiv.ofUnique

lemma rank_two [Finite G] (e : G ≃+ ZMod 2 × ZMod 2) : pRank 2 G = 2 := by
  let k : (Fin 2 → ZMod 2) ≃+ ZMod 2 × ZMod 2 :=
    { toEquiv := finTwoArrowEquiv _
      map_add' := fun _ _ => rfl }
  exact elementary_pRank 2 (s := 0) (t := 2)
    ((e.trans k.symm).trans AddEquiv.uniqueProd.symm)

lemma rank_one [Finite G] (e : G ≃+ ZMod 4) : pRank 2 G = 1 := by
  let k := AddEquiv.piUnique (fun _ : Fin 1 => ZMod 4)
  exact elementary_pRank 2 (s := 1) (t := 0)
    ((e.trans k.symm).trans AddEquiv.prodUnique.symm)

variable {X : Type} [PartialOrder X] (o : Ordinary 8 sizes X)

lemma critical :
    pRank 2 (TorCok (criticalMatrix 8 (upZ o 2))) =
      171 + pRank 2 (TorCok (upZ o 2 * (upZ o 2)ᵀ)) := by
  rw [critical_rank (ordinary_prefix o) 2 (by decide), Fintype.card_fin, Fintype.card_fin]
  apply congrArg (· + pRank 2 (TorCok (upZ o 2 * (upZ o 2)ᵀ)))
  change sizes 3 - sizes 2 - 1 = 171
  rw [sizes_eq.2.2.1,sizes_eq.2.2.2]

theorem zero_case :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary 8 sizes X),
      Subsingleton (TorCok (upZ o 2)) ∧ Subsingleton (TorCok (upZ o 2 * (upZ o 2)ᵀ)) ∧
      pRank 2 (TorCok (criticalMatrix 8 (upZ o 2))) = 171 := by
  obtain ⟨X,po,o,ht,hg⟩ := directed_zero
  exact ⟨X,po,o,ht,hg,by rw [critical,rank_zero]⟩

theorem split_case :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary 8 sizes X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 2 (by decide) 0)) ∧
      pRank 2 (TorCok (criticalMatrix 8 (upZ o 2))) = 173 := by
  obtain ⟨X,po,o,e,hw⟩ := matching
  obtain ⟨f⟩ := (ordinary_prefix o).binary_hyperbolic e (by rw [hw]; decide)
  letI := torCok_finite (upZ o 2 * (upZ o 2)ᵀ)
  exact ⟨X,po,o,⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    ⟨f⟩,by rw [critical,rank_two f.toAddEquiv]⟩

theorem cyclic_case :
    ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary 8 sizes X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (Isometry (ordinaryMarked o) (squareCyclic 2 (by decide))) ∧
      pRank 2 (TorCok (criticalMatrix 8 (upZ o 2))) = 172 := by
  obtain ⟨X,po,o,e,hw⟩ := clique
  obtain ⟨f⟩ := (ordinary_prefix o).binary_cyclic e (by rw [hw]; decide)
  letI := torCok_finite (upZ o 2 * (upZ o 2)ᵀ)
  exact ⟨X,po,o,⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    ⟨f⟩,by rw [critical,rank_one f.toAddEquiv]⟩

end Eight
end
end TorsionRealization
