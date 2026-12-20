import SpreadTwists

/-!
# The five rows of the parameter-64 table

Each row specifies the actual action on the slots, the kernel of the
projection from the base presentation, the up and Gram torsion groups,
and the marked isometry class in an ordinary differential poset.
-/
namespace TorsionRealization.Table64
open Finset Graph Round Matrix
open scoped Classical
noncomputable section

variable {H : Type} [AddCommGroup H] [Finite H] {π : A →+ H}
  {x y : A} {L M : Layout plane}

def Swaps (L M : Layout plane) (x y : A) : Prop :=
  ∃ σ : Equiv.Perm V, M.family none = rename σ (L.family none) ∧
    (∀ v ∉ Set.range slot, σ v = v) ∧
    ∀ a i, σ (slot (a,i)) = slot (twist x y i a,i)

lemma Swaps.untouched (s : Swaps L M 0 0) (h : OneStar none L M) : M = L := by
  obtain ⟨σ,eq,off,slots⟩ := s
  have iden : σ = Equiv.refl _ := by
    ext v
    by_cases hv : v ∈ Set.range slot
    · obtain ⟨⟨a,i⟩,rfl⟩ := hv
      rw [slots,still 0 0 i (by simp [diff])]
      rfl
    exact off _ hv
  rw [iden] at eq
  have fam : M.family = L.family := by
    funext p
    by_cases e : p = none
    · subst p
      simpa [rename] using eq
    exact h.same p e
  cases M
  cases L
  cases fam
  rfl

def Row (L : Layout plane) (π : A →+ H) (x y : A) : Prop :=
  π.ker = AddSubgroup.closure ({x,y} : Set A) ∧
  ∃ M : Layout plane, OneStar none L M ∧ Swaps L M x y ∧ (x = 0 → y = 0 → M = L) ∧
    Sizes M ∧ OnRanks L.sizes M ∧ L.Cᵀ * L.C = M.Cᵀ * M.C ∧
    (∃ u : Cok M.Cᵀ ≃+ H, ∀ v, u (cls M.C v) = π (tag v)) ∧
    Nonempty (TorCok M.C ≃+ H) ∧ Nonempty (TorCok (M.C * M.Cᵀ) ≃+ H × H) ∧
    Carries L.sizes M (hyperbolic H)

theorem row (base : Base L) (sz : Sizes L) (onto : Function.Surjective π)
    (k : Generated π x y) : Row L π x y := by
  obtain ⟨M,one,eq,u,hu⟩ := select base onto (switch k)
  obtain ⟨f⟩ := paired onto u hu
  have s : Swaps L M x y := by
    refine ⟨_,eq,change_fix _,fun a i => ?_⟩
    rw [change_slot]
    rfl
  have size : Sizes M := by unfold Sizes; rw [← one.sizes]; exact sz
  exact ⟨k.kernel,M,one,s,by rintro rfl rfl; exact s.untouched one,
    size,one.occurs,L.same_gram M,⟨u,hu⟩,⟨(torCokTranspose _ M.injective).trans u⟩,
    ⟨f.toAddEquiv.trans ((AddEquiv.refl _).prodCongr (dual_equiv H).some)⟩,
    one.occurs.carries f⟩

/-- In order, the groups T are C₄ × C₂, C₄, C₂², C₂, and 0.
In every row the Gram group is a double with the hyperbolic pairing. -/
theorem five_examples :
    ∃ L : Layout plane, Base L ∧ Sizes L ∧
      Row L (AddMonoidHom.id A) 0 0 ∧
      Row L (AddMonoidHom.fst (ZMod 4) (ZMod 2)) (0,1) 0 ∧
      Row L reduce (2,0) 0 ∧
      Row L (AddMonoidHom.snd (ZMod 4) (ZMod 2)) (1,0) 0 ∧
      Row L (0 : A →+ ZMod 1) (1,0) (0,1) := by
  obtain ⟨L,h,sz⟩ := original
  exact ⟨L,h,sz,row h sz Function.surjective_id no_kernel,
    row h sz (fun c => ⟨(c,0),rfl⟩) vertical,
    row h sz reduce_onto middle,
    row h sz (fun c => ⟨(0,c),rfl⟩) horizontal,
    row h sz (fun c => ⟨0,Subsingleton.elim _ _⟩) total_kernel⟩

end
end TorsionRealization.Table64
