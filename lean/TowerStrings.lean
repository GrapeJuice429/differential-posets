import TowerPencil

/-!
# From integral cyclic strings to polynomial Smith form

Each string uses powers of the given operator on its generator. A unipotent
row operation adds the higher coordinates, weighted by the corresponding
powers of X, to the first coordinate. The resulting relation lattice is
diagonal. The noninitial coordinates contribute unit diagonal entries.
-/

noncomputable section
namespace Critical
open Module Polynomial
open scoped Classical

namespace Strings
variable {I : Type} (P : I → ℤ[X])

abbrev Index := Σ i, Fin (P i).natDegree

/-- Sum the polynomial coefficients for a complete string. -/
def assemble (y : Index P → ℤ[X]) (i : I) : ℤ[X] :=
  ∑ k : Fin (P i).natDegree, y ⟨i,k⟩ * X ^ k.val

def rest (y : Index P → ℤ[X]) (i : I) : ℤ[X] :=
  ∑ k : Fin (P i).natDegree, if k.val = 0 then 0 else y ⟨i,k⟩ * X ^ k.val

def off : Module.End ℤ[X] (Index P → ℤ[X]) where
  toFun y s := if s.2.val = 0 then rest P y s.1 else 0
  map_add' := by
    intro y z
    funext s
    simp only [Pi.add_apply]
    split
    · rw [rest,rest,rest,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp [add_mul]
    simp
  map_smul' := by
    intro a y
    funext s
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split
    · simp [rest,Finset.mul_sum,mul_ite,mul_assoc]
    simp

theorem off_apply (y : Index P → ℤ[X]) (s : Index P) :
    off P y s = if s.2.val = 0 then rest P y s.1 else 0 := rfl

theorem off_sq (y : Index P → ℤ[X]) : off P (off P y) = 0 := by
  funext s
  rw [off_apply]
  split
  · apply Finset.sum_eq_zero
    intro k _
    by_cases h : k.val = 0 <;> simp [off_apply,h]
  rfl

def shear : (Index P → ℤ[X]) ≃ₗ[ℤ[X]] (Index P → ℤ[X]) where
  __ := LinearMap.id + off P
  invFun y := y - off P y
  left_inv y := by simp [off_sq]
  right_inv y := by simp [off_sq]

theorem shear_first (y : Index P → ℤ[X]) {i : I} (k : Fin (P i).natDegree)
    (hk : k.val = 0) : shear P y ⟨i,k⟩ = assemble P y i := by
  change y ⟨i,k⟩ + off P y ⟨i,k⟩ = _
  rw [off_apply,if_pos hk,assemble,rest,← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  simp only [if_pos hk,add_zero]
  rw [← Finset.sum_erase_add _ (fun l => y ⟨i,l⟩ * X ^ l.val) (Finset.mem_univ k),
    hk,pow_zero,mul_one,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  exact if_neg fun h => (Finset.mem_erase.mp hl).1 (Fin.ext (h.trans hk.symm))

def factors (s : Index P) : ℤ[X] := if s.2.val = 0 then P s.1 else 1

theorem factors_nonzero (h : ∀ i, (P i).Monic) (s : Index P) : factors P s ≠ 0 := by
  unfold factors
  split
  · exact (h _).ne_zero
  exact one_ne_zero

theorem factors_chain (h : ∀ i j, P i ∣ P j ∨ P j ∣ P i) (s t : Index P) :
    factors P s ∣ factors P t ∨ factors P t ∣ factors P s := by
  unfold factors
  split <;> split <;> simp [h]

theorem shear_dvd (y : Index P → ℤ[X]) :
    (∀ i, P i ∣ assemble P y i) ↔ ∀ s, factors P s ∣ shear P y s := by
  constructor
  · rintro h ⟨i,k⟩
    change (if k.val = 0 then P i else 1) ∣ _
    split
    · rename_i hk
      rw [shear_first _ _ k hk]
      exact h _
    exact one_dvd _
  intro h i
  by_cases hi : 0 < (P i).natDegree
  · let k : Fin (P i).natDegree := ⟨0,hi⟩
    have hs := h ⟨i,k⟩
    rw [shear_first _ _ _ rfl] at hs
    simpa [factors,k] using hs
  have : IsEmpty (Fin (P i).natDegree) := ⟨fun k => hi (lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
  simp [assemble]

end Strings

namespace CyclicAt
open Strings
variable {I M : Type} [Fintype I] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {P : I → ℤ[X]} {T : Module.End ℤ M} {v : I → M}
  (H : CyclicAt 0 T P v)

include H in
theorem string_basis :
    ∃ b : Basis (Index P) ℤ M, ∀ i (k : Fin (P i).natDegree),
      b ⟨i,k⟩ = aeval T (X ^ k.val : ℤ[X]) (v i) := by
  have hs : Function.Surjective H.presentation := by
    intro x
    obtain ⟨y,z,h⟩ := H.spansMod x
    exact ⟨y,by simpa using h⟩
  let e := LinearEquiv.ofBijective H.presentation ⟨H.injective (by simp),hs⟩
  let b (i : I) : Basis (Fin (P i).natDegree) ℤ (AdjoinRoot (P i)) :=
    (AdjoinRoot.powerBasis' (H.monic i)).basis
  refine ⟨(Pi.basis b).map e,?_⟩
  intro i k
  rw [Basis.map_apply,Pi.basis_apply b ⟨i,k⟩]
  change H.presentation (Pi.single i (b i k)) = _
  rw [presentation_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    have he : b i k = AdjoinRoot.mk (P i) (X ^ k.val) := by
      rw [_root_.map_pow,AdjoinRoot.mk_X]
      exact (AdjoinRoot.powerBasis' (H.monic i)).basis_eq_pow k
    rw [he,cyclicMap_mk]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,map_zero]
  simp

include H in
theorem polynomial_smith (hc : ∀ i j, P i ∣ P j ∨ P j ∣ P i) : PolynomialSmith T := by
  obtain ⟨b,hb⟩ := H.string_basis
  apply Pencil.smith_of_kernel b T (factors P) (factors_nonzero _ H.monic)
    (factors_chain _ hc) (shear P)
  intro y
  rw [← shear_dvd,Pencil.contract_apply,Fintype.sum_sigma]
  have he : (∑ i, ∑ k : Fin (P i).natDegree, aeval T (y ⟨i,k⟩) (b ⟨i,k⟩)) =
      ∑ i, aeval T (assemble P y i) (v i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [assemble,_root_.map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hb,_root_.map_mul,Module.End.mul_apply]
  rw [he]
  constructor
  · exact fun h => H.relation (by simp) _ h
  intro h
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨f,hf⟩ := h i
  rw [hf,mul_comm,_root_.map_mul,Module.End.mul_apply,H.kill,map_zero]

end CyclicAt
end Critical
