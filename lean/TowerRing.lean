import TowerFourier

/-!
# The lattice of virtual characters

Coordinates are multiplicities of irreducibles. Tensor multiplication is obtained
from actual intertwining spaces, so its matrix has integer entries.
-/

noncomputable section
namespace Critical

abbrev Virtual (G : Type) [Group G] [Fintype G] := IrreducibleCharacter G → ℤ

namespace Virtual
open Gaetz Characters
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

def character : Virtual G →ₗ[ℤ] (G → ℂ) where
  toFun x := synth (fun χ => x χ)
  map_add' := by
    intro x y
    funext g
    simp [synth,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    funext g
    simp [synth,mul_assoc,← Finset.mul_sum]

theorem character_apply (x : Virtual G) (g : G) :
    character x g = ∑ χ, (x χ : ℂ) * χ.val g := rfl

theorem character_pair (x : Virtual G) (χ : IrreducibleCharacter G) :
    characterPair (character x) χ.val = (x χ : ℂ) :=
  synth_pair _ χ

theorem character_class (x : Virtual G) : IsClassFunction (character x) :=
  synth_class _

theorem character_injective : Function.Injective (character (G := G)) := by
  intro x y h
  funext χ
  apply Int.cast_injective (α := ℂ)
  rw [← character_pair x, h, character_pair]

def basis (χ : IrreducibleCharacter G) : Virtual G := Pi.single χ 1

@[simp] theorem character_basis (χ : IrreducibleCharacter G) :
    character (basis χ) = χ.val := by
  funext g
  simp [character_apply,basis,Pi.single_apply,ite_mul]

theorem expand (x : Virtual G) : ∑ χ, x χ • basis χ = x := by
  funext χ
  simp [basis,Finset.sum_apply,Pi.single_apply,mul_ite]

def unit (G : Type) [Group G] [Fintype G] : Virtual G := basis (trivialChar G)

@[simp] theorem character_unit (G : Type) [Group G] [Fintype G] :
    character (unit G) = 1 := character_basis _

def dimension : Virtual G →ₗ[ℤ] ℤ where
  toFun x := ∑ χ, x χ * charDegree χ
  map_add' := by
    intro x y
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    simp [mul_assoc,← Finset.mul_sum]

theorem dimension_eq (x : Virtual G) : (dimension x : ℂ) = character x 1 := by
  simp [dimension,character_apply,charDegree_one]

@[simp] theorem dimension_unit (G : Type) [Group G] [Fintype G] :
    dimension (unit G) = 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [dimension_eq,character_unit,Int.cast_one]
  rfl

theorem dimension_ne_zero (G : Type) [Group G] [Fintype G] :
    dimension (G := G) ≠ 0 := by
  intro h
  have he := dimension_unit G
  rw [h] at he
  exact zero_ne_one he

theorem tensor_pair (χ ψ θ : IrreducibleCharacter G) :
    ∃ d : ℕ, characterPair (χ.val * ψ.val) θ.val = (d : ℂ) := by
  obtain ⟨_,R,_,hr⟩ := unpackIrrep χ
  obtain ⟨_,S,_,hs⟩ := unpackIrrep ψ
  obtain ⟨_,T,_,ht⟩ := unpackIrrep θ
  rw [hr,hs,ht,← ComplexRep.char_tensor]
  exact ⟨_, (hom_characterPair (matrixRep T) ((matrixRep R).tprod (matrixRep S))).symm⟩

def tensorBasis (χ ψ : IrreducibleCharacter G) : Virtual G :=
  fun θ => (tensor_pair χ ψ θ).choose

theorem character_tensorBasis (χ ψ : IrreducibleCharacter G) :
    character (tensorBasis χ ψ) = χ.val * ψ.val := by
  apply class_ext (character_class _)
  · intro t g
    rw [Pi.mul_apply,Pi.mul_apply,class_of_irred χ,class_of_irred ψ]
  intro θ
  rw [character_pair,(tensor_pair χ ψ θ).choose_spec,tensorBasis,Int.cast_natCast]

def tensor (x y : Virtual G) : Virtual G :=
  ∑ χ, ∑ ψ, (x χ * y ψ) • tensorBasis χ ψ

theorem character_tensor (x y : Virtual G) :
    character (tensor x y) = character x * character y := by
  funext g
  simp only [tensor,map_sum,map_smul,character_tensorBasis,Finset.sum_apply,Pi.smul_apply,
    Pi.mul_apply]
  rw [character_apply,character_apply,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [zsmul_eq_mul,Int.cast_mul]
  ring

/-- Multiplication by a fixed virtual representation in the representation ring. -/
def mulBy (x : Virtual G) : Module.End ℤ (Virtual G) where
  toFun y := tensor x y
  map_add' := by
    intro y z
    apply character_injective
    rw [map_add,character_tensor,character_tensor,character_tensor,map_add,mul_add]
  map_smul' := by
    intro a y
    apply character_injective
    simp only [RingHom.id_apply,map_smul,character_tensor,mul_smul_comm]

@[simp] theorem character_mulBy (x y : Virtual G) :
    character (mulBy x y) = character x * character y := character_tensor _ _

theorem dimension_mulBy (x y : Virtual G) :
    dimension (mulBy x y) = dimension x * dimension y := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul,dimension_eq,dimension_eq,dimension_eq,character_mulBy,Pi.mul_apply]

end Virtual
end Critical
