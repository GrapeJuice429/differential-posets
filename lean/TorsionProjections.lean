import TorsionFamily

/-!
# Selecting a target by quotienting the full label group

A projection to the product of marked subgroups can be precomposed with any
surjection, allowing the extra auxiliary factors in the construction. Killing
the kernel of the selected coordinate gives precisely that target's subgroup.
-/

namespace TorsionRealization
noncomputable section
open Matrix Function

variable {I : Type*} {H : I → Type*} [∀ i, AddCommGroup (H i)] {A : Type*} [AddCommGroup A]

/-- Projection to a selected factor, following the common projection. -/
def selectHom (π : A →+ ((i : I) → H i)) (k : I) : A →+ H k :=
  (Pi.evalAddMonoidHom H k).comp π

@[simp] theorem selectHom_apply (π : A →+ ((i : I) → H i)) (k : I) (a : A) :
    selectHom π k a = π a k := rfl

theorem selectHom_surjective {π : A →+ ((i : I) → H i)} (hπ : Surjective π) (k : I) :
    Surjective (selectHom π k) := by
  classical
  intro y
  obtain ⟨a, ha⟩ := hπ (Pi.single k y)
  exact ⟨a, by rw [selectHom_apply, ha, Pi.single_eq_same]⟩

/-- Projection of the full product of groups. -/
def productProjection (H : I → Type*) [∀ i, AddCommGroup (H i)] (k : I) :
    ((i : I) → H i) →+ H k := selectHom (.id _) k

@[simp] theorem productProjection_apply (k : I) (x : (i : I) → H i) :
    productProjection H k x = x k := rfl

theorem productProjection_surjective (H : I → Type*) [∀ i, AddCommGroup (H i)] (k : I) :
    Surjective (productProjection H k) :=
  selectHom_surjective (H := H) (π := AddMonoidHom.id ((i : I) → H i)) (fun y => ⟨y, rfl⟩) k

/-- The quotient by every other summand, including any common auxiliary kernel. -/
def selectedQuotient {π : A →+ ((i : I) → H i)} (hπ : Surjective π) (k : I) :
    A ⧸ (selectHom π k).ker ≃+ H k :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ (selectHom_surjective hπ k)

@[simp] theorem selectedQuotient_apply {π : A →+ ((i : I) → H i)} (hπ : Surjective π)
    (k : I) (x : A) :
    selectedQuotient hπ k (QuotientAddGroup.mk' (selectHom π k).ker x) = π x k := rfl

variable {G : I → Type*} [∀ i, AddCommGroup (G i)] {J : I → Type*} [∀ i, Fintype (J i)]

/-- Reconstruction from one set of integral columns and a selected quotient
presentation. Each vertex is required to go to its label in the quotient.
The isometry returned here agrees on every such generator. -/
theorem encode_selected (X : ∀ i, Marked (G i)) (d : (i : I) → J i → ℕ)
    (hd : ∀ i j, 1 < d i j) (e : ∀ i, (X i).H ≃+ CyclicProd (d i)) :
    ∃ M : Matrix (Σ i, J i) (Σ i, J i) ℤ, M.IsSymm ∧
      (∀ a b, a.1 ≠ b.1 → M a b = 0) ∧
      ∀ (k : I) {A B V : Type} [AddCommGroup A] [Fintype B] [Fintype V] [DecidableEq V]
        (π : A →+ ((i : I) → (X i).H)) (_ : Surjective π)
        (C : Matrix B V ℤ) (hC : Injective C.mulVecLin)
        (u : Cok Cᵀ ≃+ A ⧸ (selectHom π k).ker)
        (a : V → A) (w : V → (Σ i, J i) → ℤ) (N : ℕ),
        (∀ b, familyOrder d b ∣ N) →
        (∀ v, u (cls C v) = QuotientAddGroup.mk' _ (a v)) →
        (∀ v b, (w v b : ZMod (familyOrder d b)) = familyCoords e (π (a v)) b) →
        (∀ b b', (∑ v, w v b * w v b') ≡ M b b' [ZMOD (N : ℤ)^2]) →
        ∃ f : Isometry (gramMarked C hC) (X k),
          ∀ v, f.toAddEquiv (markMap C hC (cls C v)) = (π (a v) k : G k) := by
  obtain ⟨M, hs, hzero, h⟩ := encode_family X d hd e
  refine ⟨M, hs, hzero, ?_⟩
  intro k A B V _ _ _ _ π hπ C hC u a w N hN hu hw hc
  let uk := u.trans (selectedQuotient hπ k)
  have hu' (v : V) : uk (cls C v) = π (a v) k := by
    rw [show uk = u.trans (selectedQuotient hπ k) from rfl, AddEquiv.trans_apply, hu,
      selectedQuotient_apply]
  have hw' (v : V) (j : J k) : (w v ⟨k, j⟩ : ZMod (d k j)) = e k (uk (cls C v)) j := by
    rw [hu']
    exact hw v ⟨k, j⟩
  obtain ⟨f, hf⟩ := h k C hC uk w N hN hw' hc
  exact ⟨f, fun v => by rw [hf, hu']⟩

end
end TorsionRealization
