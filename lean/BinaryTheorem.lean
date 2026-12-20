import BinaryMixed
import BinaryFamilies
import ExampleTen

/-! # Exact parameters for binary torsion, in actual ordinary differential posets -/
namespace TorsionRealization
open Matrix Differential
noncomputable section

namespace Binary

theorem split_realization {r : ℕ} (hr : 8 ≤ r) (he : Even r) :
    ∃ (p : ℕ → ℕ) (w : ℕ), Realizes r p w ∧ Even w := by
  by_cases hd : 4 ∣ r
  · exact ⟨_,_,regular_split hr hd,he.mul_right _⟩
  by_cases e : r = 10
  · subst r
    exact ⟨_,_,Ten.realize,by decide⟩
  rw [Nat.even_iff] at he
  let t := r / 4
  have h : r = 4*t+2 := by unfold t; omega
  have ht : 3 ≤ t := by omega
  rw [h]
  exact ⟨_,_,Mixed.realize ht, (by decide : Even 4).mul_right _⟩

theorem element {G : Type*} [AddCommGroup G] (e : G ≃+ ZMod 2) :
    ∃ x : G, x ≠ 0 ∧ (2 : ℕ) • x = 0 := by
  refine ⟨e.symm 1,?_,?_⟩
  · exact fun eq => (by simpa using congrArg e eq : False)
  · rw [← map_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 0 by decide,map_zero]

end Binary

theorem binary_split_iff (r : ℕ) :
    (∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (TorCok (upZ o 2 * (upZ o 2)ᵀ) ≃+ ZMod 2 × ZMod 2)) ↔
    8 ≤ r ∧ Even r := by
  constructor
  · rintro ⟨_,_,_,o,⟨e⟩,_⟩
    obtain ⟨x,hx,ht⟩ := Binary.element e
    exact ordinary_binary_minimal o hx ht
  · rintro ⟨hr,he⟩
    obtain ⟨p,w,h,hw⟩ := Binary.split_realization hr he
    exact ⟨p,h.split hw⟩

theorem binary_cyclic_iff (r : ℕ) :
    (∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (TorCok (upZ o 2 * (upZ o 2)ᵀ) ≃+ ZMod 4)) ↔
    0 < r ∧ 8 ∣ r := by
  constructor
  · rintro ⟨_,_,_,o,e,f⟩
    exact ordinary_cyclic_minimal o e f
  · rintro ⟨hr,hd⟩
    have h := Binary.clique_cyclic hr hd
    have u : Odd (r/4+1) := by rw [Nat.odd_iff]; omega
    exact ⟨_,h.cyclic ((show Odd (2*(r/4+1)+1) from ⟨_,rfl⟩).mul u)⟩

theorem binary_torsion_iff (r : ℕ) :
    (∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
      (x : TorCok (upZ o 2)), x ≠ 0 ∧ (2 : ℕ) • x = 0) ↔
    8 ≤ r ∧ Even r := by
  constructor
  · rintro ⟨_,_,_,o,_,hx,ht⟩
    exact ordinary_binary_minimal o hx ht
  · intro h
    obtain ⟨p,X,po,o,⟨e⟩,_⟩ := (binary_split_iff r).mpr h
    exact ⟨p,X,po,o,Binary.element e⟩

end
end TorsionRealization
