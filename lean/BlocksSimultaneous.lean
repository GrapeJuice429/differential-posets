import BlocksSelect
import TorsionProjections

/-! # Simultaneous torsion groups, with shared ranks and a shared Gram matrix -/
namespace TorsionRealization
open Finset Matrix Function
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- A single construction for all quotients of the label group. -/
theorem common_progression (ha : 3 ≤ Fintype.card A) (hz : ∑ a : A, a = 0)
    (r : ℕ) (hr : Fintype.card A ^ 2 ≤ r) (hd : (Fintype.card A * 6) ∣ r) :
    Nonempty (Common r A) := by
  obtain ⟨m,rfl⟩ := hd
  rw [pow_two,Nat.mul_assoc] at hr
  have hm := Nat.le_of_mul_le_mul_left hr (show 0 < Fintype.card A by omega)
  obtain ⟨X,_,card,⟨s⟩⟩ := Skolem.exists_of_six m (by omega)
  obtain ⟨O,_,eq⟩ := exists_subset_card_eq (s := (univ : Finset X))
    (n := Fintype.card X + 1 - Fintype.card A) (by rw [card_univ]; omega)
  let M : Core.Model (Fintype.card A * 6 * m) A X :=
    ⟨s.rule,O,ha,hz,by omega,by omega,by rw [card,Nat.add_sub_cancel,Nat.mul_assoc]⟩
  exact M.common (((show Even 6 from ⟨3,rfl⟩).mul_left _).mul_right _)

variable {I : Type} {H : I → Type} [∀ i, AddCommGroup (H i)]

/-- The unpaired simultaneous result. The existential rank witnesses
are ordinary posets. A choice of the target only changes one star. -/
def Together (r : ℕ) (H : I → Type) [∀ i, AddCommGroup (H i)] : Prop :=
  ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
    (p : P) (L : Layout S), OnRanks L.sizes L ∧
    ∀ i, ∃ M : Layout S, OneStar p L M ∧ OnRanks L.sizes M ∧ L.Cᵀ * L.C = M.Cᵀ * M.C ∧
      Nonempty (Cok M.Cᵀ ≃+ H i) ∧ Nonempty (TorCok M.C ≃+ H i)

omit [Fintype A] in
theorem Common.together {r : ℕ} (c : Common r A)
    (π : A →+ ((i : I) → H i)) (hπ : Surjective π) : Together r H := by
  refine ⟨c.P,c.V,c.fp,c.fv,c.stars,c.pin,c.original,c.original.on_sizes,?_⟩
  intro i
  obtain ⟨M,hs,e,_⟩ := c.select (selectHom π i) (selectHom_surjective hπ i)
  exact ⟨M,hs,hs.occurs,c.original.same_gram M,⟨e⟩,
    ⟨(torCokTranspose M.C M.injective).trans e⟩⟩

/-- For every sufficiently large multiple of one positive integer, realize
all members of a finite family, including any trivial members. -/
theorem simultaneous_torsion (H : I → Type) [∀ i, AddCommGroup (H i)] [Finite I]
    [∀ i, Finite (H i)] : ∃ L B : ℕ, 0 < L ∧ ∀ r ≥ B, L ∣ r → Together r H := by
  letI := Fintype.ofFinite I
  letI (i : I) := Fintype.ofFinite (H i)
  let U := ((i : I) → H i) × ZMod 2
  let E := U × ZMod 2
  have he : Even (Fintype.card U) := by
    unfold U
    rw [Fintype.card_prod,ZMod.card]
    exact even_two.mul_left _
  have ha : 3 ≤ Fintype.card E := by
    have hp := Fintype.card_pos (α := U)
    unfold E
    rw [Fintype.card_prod,ZMod.card]
    rw [Nat.even_iff] at he
    omega
  have hz : ∑ a : E, a = 0 := product_total he (by rw [ZMod.card]; exact even_two)
  let π : E →+ ((i : I) → H i) := (AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)
  have hπ : Surjective π := fun x => ⟨((x,0),0),rfl⟩
  refine ⟨Fintype.card E * 6,(Fintype.card E)^2,by omega,?_⟩
  intro r hr hd
  obtain ⟨c⟩ := common_progression ha hz r hr hd
  exact c.together π hπ

end
end TorsionRealization
