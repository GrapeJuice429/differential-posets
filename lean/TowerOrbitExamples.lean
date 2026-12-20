import TowerOrbit
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Fin.VecNotation

/-!
# Two degree lists for groups of order 32

The inversion action and the full unit group action have distinct
weight-orbit decompositions. The elementary finite checks below verify
the orbit supports and twists, the fixed-point sums, and separation.
All complex character and representation assertions use the preceding
general proofs.
-/
namespace Critical.Orbit
open Gaetz Multiplicative

abbrev Reflection := Multiplicative (ZMod 2)

def invert : Reflection →* (ZMod 16)ˣ where
  toFun b := if b.toAdd = 0 then 1 else -1
  map_one' := by decide
  map_mul' := by decide

def rotations : DihedralGroup 16 ≃* Affine invert where
  toFun
    | .r k => ⟨ofAdd k,1⟩
    | .sr k => ⟨ofAdd (-k),ofAdd 1⟩
  invFun z := if z.right.toAdd = 0 then .r z.left.toAdd else .sr (-z.left.toAdd)
  left_inv := by
    rintro (i|i)
    · exact if_pos rfl
    · exact congrArg DihedralGroup.sr (neg_neg i)
  right_inv := by
    rintro ⟨x,b⟩
    rcases (show ∀ a : Reflection, a = 1 ∨ a = ofAdd 1 by decide) b with rfl|rfl
    · rfl
    · exact congrArg (fun k => (⟨ofAdd k,ofAdd 1⟩ : Affine invert)) (neg_neg x.toAdd)
  map_mul' := by
    rintro (i|i) (j|j)
    · apply SemidirectProduct.ext
      · change ofAdd (i+j) = ofAdd (i+(1:ZMod 16)*j)
        rw [one_mul]
      · rfl
    · apply SemidirectProduct.ext
      · change ofAdd (-(j-i)) = ofAdd (i+(1:ZMod 16)*(-j))
        congr 1; ring
      · rfl
    · apply SemidirectProduct.ext
      · change ofAdd (-(i+j)) = ofAdd (-i+(-1:ZMod 16)*j)
        congr 1; ring
      · rfl
    · apply SemidirectProduct.ext
      · change ofAdd (j-i) = ofAdd (-i+(-1:ZMod 16)*(-j))
        congr 1; ring
      · change (1 : Reflection) = ofAdd 1 * ofAdd 1
        decide

def dihedralLabels : Fin 11 → Label 16 Reflection :=
  ![⟨{0},fun _ => 0⟩,⟨{0},toAdd⟩,⟨{8},fun _ => 0⟩,⟨{8},toAdd⟩,
    ⟨{1,15},fun _ => 0⟩,⟨{2,14},fun _ => 0⟩,⟨{3,13},fun _ => 0⟩,
    ⟨{4,12},fun _ => 0⟩,⟨{5,11},fun _ => 0⟩,⟨{6,10},fun _ => 0⟩,
    ⟨{7,9},fun _ => 0⟩]

def dihedralDegrees : Fin 11 → ℕ := ![1,1,1,1,2,2,2,2,2,2,2]

abbrev Units8 := (ZMod 8)ˣ
abbrev Hol := Affine (MonoidHom.id Units8)

/-- The three nontrivial signs of the unit group of order four. -/
def sign3 (a : Units8) : ZMod 2 := if a.val = 3 ∨ a.val = 7 then 1 else 0
def sign5 (a : Units8) : ZMod 2 := if a.val = 5 ∨ a.val = 7 then 1 else 0
def sign7 (a : Units8) : ZMod 2 := if a.val = 3 ∨ a.val = 5 then 1 else 0

def holLabels : Fin 11 → Label 8 Units8 :=
  ![⟨{0},fun _ => 0⟩,⟨{0},sign3⟩,⟨{0},sign5⟩,⟨{0},sign7⟩,
    ⟨{4},fun _ => 0⟩,⟨{4},sign3⟩,⟨{4},sign5⟩,⟨{4},sign7⟩,
    ⟨{2,6},fun _ => 0⟩,⟨{2,6},sign5⟩,⟨{1,3,5,7},fun _ => 0⟩]

def holDegrees : Fin 11 → ℕ := ![1,1,1,1,1,1,1,1,2,2,4]

set_option maxHeartbeats 1000000 in
lemma good_dihedral : ∀ i, Good invert (dihedralLabels i) := by decide
set_option maxHeartbeats 1000000 in
lemma apart_dihedral : ∀ i j, i ≠ j → Apart invert (dihedralLabels i) (dihedralLabels j) := by
  decide
set_option maxHeartbeats 1000000 in
lemma good_hol : ∀ i, Good (MonoidHom.id Units8) (holLabels i) := by decide
set_option maxHeartbeats 1000000 in
lemma apart_hol : ∀ i j, i ≠ j → Apart (MonoidHom.id Units8) (holLabels i) (holLabels j) := by
  decide


/-- A list of actual orbit representatives with their orbit sizes. -/
def OrbitList {n k : ℕ} [NeZero n] {A : Type} [Group A] [Fintype A]
    (v : A →* (ZMod n)ˣ) (f : Fin k → ZMod n) (sizes : Fin k → ℕ) : Prop :=
  (∀ x : ZMod n, ∃ i, x ∈ Finset.univ.image (fun a => f i * (v a : ZMod n))) ∧
  (∀ i j a, f i * (v a : ZMod n) = f j → i = j) ∧
  (∀ i, (Finset.univ.image (fun a => f i * (v a : ZMod n))).card = sizes i)

set_option maxHeartbeats 1000000 in
theorem dihedral_orbits :
    OrbitList invert ![0,8,1,2,3,4,5,6,7] ![1,1,2,2,2,2,2,2,2] := by
  unfold OrbitList
  decide

set_option maxHeartbeats 1000000 in
theorem hol_orbits :
    OrbitList (MonoidHom.id Units8) ![0,4,2,1] ![1,1,2,4] := by
  unfold OrbitList
  decide

theorem dihedral_degrees :
    ∃ e : Fin 11 ≃ IrreducibleCharacter (DihedralGroup 16),
      ∀ i, charDegree (e i) = dihedralDegrees i := by
  obtain ⟨e,he⟩ := complete dihedralLabels good_dihedral apart_dihedral (by decide)
  refine ⟨e.trans (charEquiv rotations.symm),fun i => ?_⟩
  have h : ∀ j, (dihedralLabels j).weights.card = dihedralDegrees j := by decide
  rw [← h,← he]
  have hval : ((e.trans (charEquiv rotations.symm)) i).val 1 = (e i).val 1 := by
    change (e i).val (rotations 1) = _
    rw [map_one]
  rw [charDegree_one,charDegree_one] at hval
  exact_mod_cast hval

theorem hol_degrees :
    ∃ e : Fin 11 ≃ IrreducibleCharacter Hol, ∀ i, charDegree (e i) = holDegrees i := by
  obtain ⟨e,he⟩ := complete holLabels good_hol apart_hol (by decide)
  have h : ∀ j, (holLabels j).weights.card = holDegrees j := by decide
  exact ⟨e,fun i => (he i).trans (h i)⟩

theorem distinct_degrees :
    ¬ ∃ e : IrreducibleCharacter (DihedralGroup 16) ≃ IrreducibleCharacter Hol,
        ∀ χ, charDegree χ = charDegree (e χ) := by
  rintro ⟨e,he⟩
  obtain ⟨f,hf⟩ := dihedral_degrees
  obtain ⟨g,hg⟩ := hol_degrees
  obtain ⟨i,hi⟩ := (f.trans e).surjective (g 10)
  change e (f i) = _ at hi
  have hz := he (f i)
  rw [hi,hf,hg] at hz
  exact (show ∀ j, dihedralDegrees j ≠ holDegrees 10 by decide) i hz

theorem dihedral_order : Fintype.card (DihedralGroup 16) = 32 := DihedralGroup.card

theorem hol_order : Fintype.card Hol = 32 :=
  (order (MonoidHom.id Units8)).trans (by decide)

end Critical.Orbit
