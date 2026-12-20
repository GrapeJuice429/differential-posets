import MarkedIdentity
import CritUnique

/-!
# Rectangular Smith forms of the up matrices

We diagonalize the transpose in integral bases. In the range of interest
there are at least as many rows as columns. All column entries, including
units, are retained. The remaining coordinates are zero rows of the
original up map.
-/
namespace TorsionRealization
open Finset Matrix Module
open scoped Classical
noncomputable section
variable {m n : ℕ} {C D : Matrix (Fin m) (Fin n) ℤ} {s t : Fin n → ℕ}

structure UpSmith (C : Matrix (Fin m) (Fin n) ℤ) (s : Fin n → ℕ) : Prop where
  diagonal : Critical.Diagonal (LinearMap.range Cᵀ.mulVecLin) s
  chain : Critical.DivChain s

theorem upSmith_exists (C : Matrix (Fin m) (Fin n) ℤ) : ∃ s, UpSmith C s := by
  have h := Critical.chain_exists (LinearMap.range Cᵀ.mulVecLin)
  rw [finrank_pi,Fintype.card_fin] at h
  obtain ⟨s,hd,hc⟩ := h
  exact ⟨s,hd,hc⟩

theorem UpSmith.unique (hs : UpSmith C s) (ht : UpSmith D t) (e : Cok Cᵀ ≃+ Cok Dᵀ) :
    s = t :=
  hs.chain.unique ht.chain (hs.diagonal.quotient.some.symm.trans
    (e.toIntLinearEquiv.trans ht.diagonal.quotient.some))

/-- Actual integral changes of basis for the rectangular map. -/
theorem UpSmith.bases (h : UpSmith C s) (hm : n ≤ m) :
    ∃ (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
      (f : (Fin m → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) × (Fin (m-n) → ℤ)),
      ∀ x i, e (Cᵀ.mulVecLin x) i = (s i : ℤ) * (f x).1 i := by
  obtain ⟨e,he⟩ := h.diagonal
  let g := (Critical.diagonalMap s).comp
    (LinearMap.fst ℤ (Fin n → ℤ) (Fin (m-n) → ℤ))
  have hg : LinearMap.range g = LinearMap.range (Critical.diagonalMap s) := by
    ext x
    exact ⟨fun ⟨a,h⟩ => ⟨a.1,h⟩,fun ⟨a,h⟩ => ⟨(a,0),h⟩⟩
  have hr : LinearMap.range (e.toLinearMap.comp Cᵀ.mulVecLin) = LinearMap.range g := by
    rw [hg]
    ext x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [Critical.range_diagonalMap,← he]
    exact ⟨fun ⟨a,h⟩ => ⟨a,e.injective h⟩,fun ⟨a,h⟩ => ⟨a,congrArg e h⟩⟩
  obtain ⟨f,hf⟩ := Critical.aligned_domains _ g (by
    simp only [finrank_prod,finrank_pi,Fintype.card_fin]
    omega) hr
  exact ⟨e,f,fun x i => congrFun (hf x).symm i⟩

theorem UnitRows.upSmith (h : UnitRows C) : UpSmith C (fun _ => 1) := by
  refine ⟨⟨LinearEquiv.refl _ _,?_⟩,fun _ _ _ => dvd_refl _⟩
  intro x
  refine iff_of_true ?_ (fun i => by simp)
  have gen (i : Fin n) : (Pi.single i (1:ℤ) : Fin n → ℤ) ∈ LinearMap.range Cᵀ.mulVecLin := by
    obtain ⟨v,hv⟩ := h i
    refine ⟨Pi.single v 1,?_⟩
    rw [mulVecLin_apply,mulVec_single_one]
    funext j
    change C v j = _
    simp [hv,Pi.single_apply,eq_comm]
  have hx : ∑ i, x i • (Pi.single i (1:ℤ) : Fin n → ℤ) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (gen i)

/-- A fixed list of Smith entries for every up map, with its domain and
codomain indexed by the common rank sizes. -/
def SameSmith {r : ℕ} {a : ℕ → ℕ} {X : Type} [PartialOrder X]
    (o : Differential.Ordinary r a X) (diag : (n : ℕ) → Fin (a n) → ℕ) : Prop :=
  ∀ n, UpSmith (upZ o n) (diag n)

theorem SameSmith.bases {r : ℕ} {a : ℕ → ℕ} {X : Type} [PartialOrder X]
    {o : Differential.Ordinary r a X} {diag : (n : ℕ) → Fin (a n) → ℕ}
    (h : SameSmith o diag) (n : ℕ) :
    ∃ (e : (Fin (a n) → ℤ) ≃ₗ[ℤ] (Fin (a n) → ℤ))
      (f : (Fin (a (n+1)) → ℤ) ≃ₗ[ℤ] (Fin (a n) → ℤ) × (Fin (a (n+1)-a n) → ℤ)),
      ∀ x i, e ((upZ o n)ᵀ.mulVecLin x) i = (diag n i : ℤ) * (f x).1 i :=
  (h n).bases (by have := o.gap_floor n; omega)

/-- Choose the Smith data from one example. They apply to every
reflection extension with the same ranks and transpose cokernel at U₂. -/
theorem choose_smith {r : ℕ} {a : ℕ → ℕ} {W H : Type} [PartialOrder W] [AddCommGroup H]
    (q : Differential.Ordinary r a W) (e : Cok (upZ q 2)ᵀ ≃+ H) :
    ∃ diag : (n : ℕ) → Fin (a n) → ℕ, ∀ {X : Type} [PartialOrder X]
      (o : Differential.Ordinary r a X), (∀ n, n ≠ 2 → UnitRows (upZ o n)) →
      (Cok (upZ o 2)ᵀ ≃+ H) → SameSmith o diag := by
  obtain ⟨s,hs⟩ := upSmith_exists (upZ q 2)
  let d (n : ℕ) : Fin (a n) → ℕ :=
    if h : n = 2 then fun i => s (Fin.cast (congrArg a h) i) else fun _ => 1
  refine ⟨d,?_⟩
  intro X _ o hu f n
  by_cases h : n = 2
  · subst n
    obtain ⟨t,ht⟩ := upSmith_exists (upZ o 2)
    have he := ht.unique hs (f.trans e.symm)
    subst t
    exact ht
  · unfold d
    rw [dif_neg h]
    exact (hu n h).upSmith

end
end TorsionRealization
