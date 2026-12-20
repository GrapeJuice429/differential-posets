import TowerStructure
import TowerYoungSmith
import Mathlib.Algebra.Group.ConjFinite

/-!
# Polynomial Smith forms for all infinite dual towers

The one- and two-class counts force group order one and two respectively.
Thus the integral Young rank criterion always applies to these towers.
-/

noncomputable section
namespace Critical
open Module Gaetz Virtual
open scoped Classical

namespace ClassCount
variable (H : Type) [Group H] [Fintype H]

theorem positive : 0 < Nat.card (ConjClasses H) := Nat.card_pos

theorem one (h : Nat.card (ConjClasses H) = 1) : Fintype.card H = 1 := by
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨A,hA⟩ := Fintype.card_eq_one_iff.mp h
  refine Fintype.card_eq_one_iff.mpr ⟨1,fun x => ?_⟩
  exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    ((hA (ConjClasses.mk x)).trans (hA (ConjClasses.mk 1)).symm))

theorem two (h : Nat.card (ConjClasses H) = 2) : Fintype.card H = 2 := by
  rw [Nat.card_eq_fintype_card] at h
  have hgt : 1 < Fintype.card H :=
    lt_of_lt_of_le (by omega : 1 < Fintype.card (ConjClasses H))
      (Fintype.card_le_of_surjective _ ConjClasses.mk_surjective)
  haveI : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp hgt
  obtain ⟨x,hx⟩ := exists_ne (1 : H)
  have hne : ConjClasses.mk x ≠ ConjClasses.mk 1 :=
    fun he => hx (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he))
  have hall : ({ConjClasses.mk x, ConjClasses.mk 1} : Finset (ConjClasses H)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hne,h])
  have he (y : H) : y ∈ MulAction.orbit (ConjAct H) x ↔ y ≠ 1 := by
    rw [ConjAct.mem_orbit_conjAct,← ConjClasses.mk_eq_mk_iff_isConj]
    have hy : ConjClasses.mk y ∈ ({ConjClasses.mk x,ConjClasses.mk 1} : Finset _) :=
      hall.symm ▸ Finset.mem_univ _
    rw [Finset.mem_insert,Finset.mem_singleton,ConjClasses.mk_eq_mk_iff_isConj (b := 1),
      isConj_one_left] at hy
    exact ⟨fun hh h' => hne (hh.symm.trans (congrArg ConjClasses.mk h')),
      fun hh => hy.resolve_right hh⟩
  have hcard : Fintype.card (MulAction.orbit (ConjAct H) x) = Fintype.card H - 1 := by
    let e : MulAction.orbit (ConjAct H) x ≃ {y : H // y ≠ 1} :=
      Equiv.subtypeEquiv (Equiv.refl H) he
    rw [Fintype.card_congr e,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  have hd := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct H) x
  rw [hcard,ConjAct.card] at hd
  have hdvd : Fintype.card H - 1 ∣ Fintype.card H := ⟨_,hd.symm⟩
  have hl := Nat.dvd_sub hdvd (dvd_refl (Fintype.card H - 1))
  rw [show Fintype.card H - (Fintype.card H - 1) = 1 from by omega] at hl
  have := Nat.eq_one_of_dvd_one hl
  omega

end ClassCount

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem DualTower.polynomial_smith (T : DualTower i r) (n : ℕ) :
    PolynomialSmith (T.system.W n) :=
  T.system.polynomial_smith_young T.ranks_eq (ClassCount.positive _)
    (fun he => T.classification.1.symm.trans (ClassCount.one _ he))
    (fun he => T.classification.1.symm.trans (ClassCount.two _ he)) n

theorem Standard.polynomial_smith (H : Type) [Group H] [Fintype H] (n : ℕ) :
    PolynomialSmith ((Standard.tower H).system.W n) :=
  (Standard.tower H).polynomial_smith n

end Critical
