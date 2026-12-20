import TowerCoordinateSupport

/-!
# The exceptional block of the lower subgroup

Intersections with single coordinate groups account for every element
of minimum nonzero support. Each proper intersection has index at
least two. The number of missing elements therefore determines a unique
exceptional block.
-/

noncomputable section
namespace Critical.Descent
open Gaetz Finset
open scoped Classical
variable {H : Type} [Group H] [Fintype H] {m : ℕ}

def part (J : Subgroup (Wreath H m)) (j : Fin m) : Subgroup H :=
  J.comap (translated j)

/-- Express the number of elements in J moving exactly r points as
the sum of the sizes of the nonidentity parts of its intersections. -/
theorem count_parts (J : Subgroup (Wreath H m)) :
    Nat.card {w : J // supportCount w.val = Fintype.card H} =
      ∑ j, (Nat.card (part J j) - 1) := by
  let A := Σ j : Fin m, {a : part J j // a ≠ 1}
  let B := {w : J // supportCount w.val = Fintype.card H}
  have ne (j : Fin m) (a : {a : part J j // a ≠ 1}) : a.val.val ≠ 1 :=
    fun h => a.property (Subtype.ext h)
  let f : A → B := fun t => ⟨⟨translated t.1 t.2.val.val,t.2.val.property⟩,
    (support_minimal _).mpr ⟨_,_,ne _ t.2,rfl⟩⟩
  have e : Function.Bijective f := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ eq
      have ee : translated i a.val.val = translated j b.val.val :=
        congrArg (fun w : B => w.val.val) eq
      obtain ⟨rfl,h⟩ := unique_coordinate (ne _ a) ee
      rw [show a = b from Subtype.ext (Subtype.ext h)]
    · rintro ⟨⟨w,hw⟩,h⟩
      obtain ⟨j,a,ha,he⟩ := (support_minimal w).mp h
      subst w
      exact ⟨⟨j,⟨⟨a,hw⟩,fun h => ha (congrArg Subtype.val h)⟩⟩,rfl⟩
  have eq := Nat.card_congr (Equiv.ofBijective f e).symm
  refine eq.trans ?_
  unfold A
  rw [Nat.card_sigma]
  apply sum_congr rfl
  intro j _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    Nat.card_eq_fintype_card]

def deficit (J : Subgroup (Wreath H m)) (j : Fin m) :=
  Fintype.card H - Nat.card (part J j)

theorem deficit_sum (J : Subgroup (Wreath H (m+1)))
    (hn : Nat.card {w : J // supportCount w.val = Fintype.card H} =
      m*(Fintype.card H - 1)) :
    ∑ j, deficit J j = Fintype.card H - 1 := by
  rw [count_parts] at hn
  have tot : (∑ j, deficit J j) + m*(Fintype.card H-1) = (m+1)*(Fintype.card H-1) := by
    rw [← hn,← sum_add_distrib]
    calc
      _ = ∑ _j : Fin (m+1), (Fintype.card H-1) := by
        apply sum_congr rfl
        intro j _
        have hle := Nat.card_le_card_of_injective (part J j).subtype Subtype.val_injective
        rw [Nat.card_eq_fintype_card (α := H)] at hle
        have hp : 0 < Nat.card (part J j) := Nat.card_pos
        unfold deficit
        omega
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Nat.succ_mul] at tot
  omega

theorem proper_deficit {J : Subgroup (Wreath H m)} {j : Fin m} (h : part J j ≠ ⊤) :
    Fintype.card H ≤ 2 * deficit J j := by
  have hne : Nat.card (part J j) ≠ Nat.card H :=
    fun e => h ((part J j).eq_top_of_card_eq e)
  obtain ⟨k,hk⟩ := (part J j).card_subgroup_dvd_card
  have hp : 0 < Nat.card H := Nat.card_pos
  have h₂ : 2 ≤ k := by
    by_contra he
    interval_cases k <;> simp_all
  have hh := Nat.mul_le_mul_left (Nat.card (part J j)) h₂
  rw [← hk,Nat.card_eq_fintype_card (α := H)] at hh
  unfold deficit
  omega

theorem exceptional (J : Subgroup (Wreath H (m+1))) (hr : 2 ≤ Fintype.card H)
    (hn : Nat.card {w : J // supportCount w.val = Fintype.card H} = m*(Fintype.card H - 1)) :
    ∃ j, Nat.card (part J j) = 1 ∧ ∀ i, i ≠ j → part J i = ⊤ := by
  have tot := deficit_sum J hn
  obtain ⟨j,hj⟩ : ∃ j, part J j ≠ ⊤ := by
    by_contra! he
    have hz : ∀ i, deficit J i = 0 := by
      intro i
      simp [deficit,he]
    simp only [hz,sum_const_zero] at tot
    omega
  have good (i) (h : i ≠ j) : part J i = ⊤ := by
    by_contra hh
    have s : ∑ k ∈ ({i,j} : Finset (Fin (m+1))), deficit J k ≤ ∑ k, deficit J k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    rw [sum_pair h,tot] at s
    have := proper_deficit hh
    have := proper_deficit hj
    omega
  refine ⟨j,?_,good⟩
  rw [sum_eq_single_of_mem j (mem_univ _)] at tot
  · unfold deficit at tot
    omega
  · intro i _ hij
    simp [deficit,good i hij]

end Critical.Descent
