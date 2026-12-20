import MarkedDirect
import MarkedTests

/-!
# Testing whether the local star switch can be genuine

For nonisometric targets the distinguished family changes and no row
and column permutations identify the resulting matrices. This also
applies to opposite signs on a single marked group of order four.
-/
namespace TorsionRealization.Direct
open Matrix
noncomputable section

variable {P V I : Type} [Fintype P] [Fintype V] {r : ℕ}
  {S : Stars r P V} {p : P} {L M : Layout S}
  {A B : Type} [AddCommGroup A] [AddCommGroup B] {Y : Marked A} {Z : Marked B}

theorem genuine_switch (h : OneStar p L M)
    (a : Isometry (gramMarked L.C L.injective) Y)
    (b : Isometry (gramMarked M.C M.injective) Z)
    (d : ¬Nonempty (Isometry Y Z)) :
    L.family p ≠ M.family p ∧
    ∀ (f : L.Top ≃ M.Top) (g : V ≃ V), ∃ i j, M.C (f i) (g j) ≠ L.C i j := by
  have nr : ∀ (f : L.Top ≃ M.Top) (g : V ≃ V), ∃ i j, M.C (f i) (g j) ≠ L.C i j := by
    intro f g
    by_contra! eq
    exact d ⟨(a.symm.trans (Reindex.gram f g eq L.injective M.injective).symm).trans b⟩
  refine ⟨fun e => ?_,nr⟩
  have eq : L.family = M.family := by
    funext q
    by_cases hq : q = p
    · exact hq ▸ e
    exact (h.same q hq).symm
  have eq' : L = M := by
    cases L
    cases M
    simpa using eq
  subst M
  obtain ⟨i,j,bad⟩ := nr (Equiv.refl _) (Equiv.refl _)
  exact bad rfl

theorem sign_switch :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℕ, 0 < r → L ∣ r →
      ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
        (pin : P) (M N : Layout S) (p : ℕ → ℕ),
        direct p M pos ∧ direct p N neg ∧ OneStar pin M N ∧
        M.Cᵀ * M.C = N.Cᵀ * N.C ∧ M.family pin ≠ N.family pin ∧
        ∀ (f : M.Top ≃ N.Top) (g : V ≃ V), ∃ i j, N.C (f i) (g j) ≠ M.C i j := by
  obtain ⟨L,hL,h⟩ := simultaneous_marked (A := fun _ : Bool => four) signs
  refine ⟨L,hL,?_⟩
  intro r hr dv
  obtain ⟨P,V,_,_,S,pin,B,_,each⟩ := h r hr dv
  obtain ⟨M,m,_,_,_,⟨a⟩,posM⟩ := each true
  obtain ⟨N,n,_,_,_,⟨b⟩,negN⟩ := each false
  exact ⟨P,V,inferInstance,inferInstance,S,pin,M,N,B.sizes,actual posM,actual negN,
    between m n,M.same_gram N,genuine_switch (between m n) a b inequivalent.2⟩

end
end TorsionRealization.Direct
