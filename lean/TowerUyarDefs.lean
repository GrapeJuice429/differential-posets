/-
Adapted from Ali Uyar, “Gaetz's conjecture on r-dual towers of finite groups,
proved in Lean 4” (2026). The statement is credited to @romechenko.
Source: https://github.com/aliuyar1234/open-math-agents/tree/f8f9b1999cda7afdac18c72cb1bc86382e5a703f
Files: statements/arxiv-1803.11168.lean and proofs/arxiv-1803.11168.lean
License: Apache 2.0. See TowerUyar-LICENSE.txt.
Changes: split and reorganized the proof, ported it to Lean and mathlib
4.24.0, and placed it in the Critical namespace. No theorem statement
from the original statement file is imported as a hypothesis.
-/
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Analysis.Complex.Norm
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gaetz's conjecture on dual towers of groups

Source: https://arxiv.org/html/1803.11168
Credit: @romechenko

This is Conjecture 1.6(b), numbered Conjecture 7(b) in the journal.
The character map identifies the complexified representation ring of a
finite group with its class functions, so the induction-restriction
identity can be stated pointwise on class functions. The Bratteli graph
uses the character inner product for its edge multiplicities.
-/

namespace Critical

open scoped BigOperators

def IsClassFunction {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∀ g x, χ (g⁻¹ * x * g) = χ x

noncomputable def induce {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (i : G →* H) (χ : G → ℂ) (x : H) : ℂ := by
  classical
  exact (∑ g : H, ∑ a : G, if g⁻¹ * x * g = i a then χ a else 0) / Fintype.card G

def IsDualTower {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (i : ∀ n, G n →* G (n + 1)) (r : ℕ) : Prop :=
  (∀ (χ : G 0 → ℂ), IsClassFunction χ → ∀ x,
    induce (i 0) χ (i 0 x) = (r : ℂ) * χ x) ∧
  (∀ n (χ : G (n + 1) → ℂ), IsClassFunction χ → ∀ x,
    induce (i (n + 1)) χ (i (n + 1) x) -
      induce (i n) (χ ∘ i n) x = (r : ℂ) * χ x)

def wreathAction (H : Type) [Group H] (n : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (Fin n → H) where
  toFun p :=
    { toFun := fun f j => f (p.symm j)
      invFun := fun f j => f (p j)
      left_inv := by intro f; funext j; simp
      right_inv := by intro f; funext j; simp
      map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Wreath (H : Type) [Group H] (n : ℕ) :=
  (Fin n → H) ⋊[wreathAction H n] Equiv.Perm (Fin n)

/-- A finite-dimensional character is irreducible exactly when its
character inner product with itself is one. -/
def IrreducibleCharacter (G : Type) [Group G] [Fintype G] :=
  {χ : G → ℂ //
    (∃ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      ∀ g, χ g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)) ∧
    (∑ g : G, Complex.normSq (χ g)) = (Fintype.card G : ℝ)}

noncomputable def branching {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (i : G →* H) (χ : IrreducibleCharacter G) (ψ : IrreducibleCharacter H) : ℂ :=
  (∑ g : G, star (χ.val g) * ψ.val (i g)) / Fintype.card G

abbrev DiagramsAt (k n : ℕ) :=
  {Y : Fin k → YoungDiagram // (∑ j, (Y j).cells.card) = n}

noncomputable def diagramEdges {k n : ℕ} (d : Fin k → ℕ)
    (Y : DiagramsAt k n) (Z : DiagramsAt k (n + 1)) : ℂ := by
  classical
  exact ∑ j : Fin k,
    if (∀ l, l ≠ j → Y.val l = Z.val l) ∧ Y.val j ≤ Z.val j ∧
      (Z.val j).cells.card = (Y.val j).cells.card + 1 then (d j : ℂ) else 0

end Critical

open Critical

namespace Critical.Gaetz

variable {A B C D : Type} [Group A] [Group B] [Group C] [Group D]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def pullChar (e : A ≃* B) (χ : IrreducibleCharacter B) : IrreducibleCharacter A :=
  ⟨fun g => χ.val (e g), by
    obtain ⟨d, ρ, hρ⟩ := χ.property.1
    exact ⟨⟨d, ρ.comp e.toMonoidHom, fun g => hρ (e g)⟩,
      (e.toEquiv.sum_comp (fun g => Complex.normSq (χ.val g))).trans
        (χ.property.2.trans (congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_congr e.toEquiv).symm))⟩⟩

def charEquiv (e : A ≃* B) : IrreducibleCharacter A ≃ IrreducibleCharacter B where
  toFun := pullChar e.symm
  invFun := pullChar e
  left_inv χ := Subtype.ext (funext fun g => congrArg χ.val (e.symm_apply_apply g))
  right_inv χ := Subtype.ext (funext fun g => congrArg χ.val (e.apply_symm_apply g))

theorem branching_transport (i : A →* B) (j : C →* D) (e : A ≃* C) (f : B ≃* D)
    (h : ∀ a, f (i a) = j (e a)) (χ : IrreducibleCharacter A) (ψ : IrreducibleCharacter B) :
    branching i χ ψ = branching j (charEquiv e χ) (charEquiv f ψ) := by
  unfold branching
  apply congrArg₂ HDiv.hDiv _ (congrArg (fun n : ℕ => (n : ℂ)) (Fintype.card_congr e.toEquiv))
  rw [← e.toEquiv.sum_comp (fun g : C => star ((charEquiv e χ).val g) * (charEquiv f ψ).val (j g))]
  apply Finset.sum_congr rfl
  intro a _
  change _ = star (χ.val (e.symm (e a))) * ψ.val (f.symm (j (e a)))
  rw [← h, f.symm_apply_apply, e.symm_apply_apply]

theorem positive_degree (χ : IrreducibleCharacter A) :
    ∃ d : ℕ, 0 < d ∧ χ.val 1 = (d : ℂ) := by
  obtain ⟨d, ρ, hρ⟩ := χ.property.1
  refine ⟨d, ?_, by simpa using hρ 1⟩
  by_contra! h
  obtain rfl : d = 0 := by omega
  have hz (g : A) : χ.val g = 0 := by simp [hρ, Matrix.trace]
  have hcard := χ.property.2
  simp [hz] at hcard
  exact (Fintype.card_ne_zero (α := A)) (by exact_mod_cast hcard.symm)

def trivialChar (A : Type) [Group A] [Fintype A] : IrreducibleCharacter A :=
  ⟨fun _ => 1, ⟨⟨1, 1, by intro g; simp⟩, by simp⟩⟩

theorem trivial_rank_unique (h : Fintype.card A = 1) (χ : IrreducibleCharacter A) :
    χ = trivialChar A := by
  classical
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h
  have hone (g : A) : g = 1 := (ha g).trans (ha 1).symm
  obtain ⟨d, hd, he⟩ := positive_degree χ
  have hc := χ.property.2
  have hχ (g : A) : χ.val g = (d : ℂ) := by rw [hone g, he]
  simp [hχ, h, Complex.normSq_natCast] at hc
  have hd1 : d = 1 := by exact_mod_cast (show (d : ℝ) = 1 by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
  exact Subtype.ext (funext fun g => by simp [hχ, hd1, trivialChar])

theorem branching_zero (i : A →* B) (h : Fintype.card A = 1)
    (χ : IrreducibleCharacter A) (ψ : IrreducibleCharacter B) :
    branching i χ ψ = ψ.val 1 := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h
  have hv (g : A) : ψ.val (i g) = ψ.val 1 := by rw [show g = 1 from (ha g).trans (ha 1).symm, map_one]
  simp [branching, trivial_rank_unique h χ, trivialChar, hv, h]

end Critical.Gaetz

namespace Critical.Gaetz

def emptyTuple (k : ℕ) : DiagramsAt k 0 := ⟨fun _ => ⊥,by simp [YoungDiagram.cells_bot]⟩

theorem empty_unique {k : ℕ} (Y : DiagramsAt k 0) : Y = emptyTuple k := by
  apply Subtype.ext
  funext j
  apply YoungDiagram.ext
  have hh := Finset.single_le_sum (f := fun l => (Y.val l).cells.card)
    (fun l _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [Y.property] at hh
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)

def oneBox : YoungDiagram where
  cells := {(0,0)}
  isLowerSet := by
    rintro ⟨x,y⟩ ⟨i,j⟩ ⟨h₁,h₂⟩ h
    obtain ⟨rfl,rfl⟩ : x = 0 ∧ y = 0 := by simpa using h
    simpa only [Finset.mem_coe,Finset.mem_singleton,Prod.mk.injEq] using (show i = 0 ∧ j = 0 from ⟨Nat.eq_zero_of_le_zero h₁,Nat.eq_zero_of_le_zero h₂⟩)

theorem oneBox_unique (Y : YoungDiagram) (h : Y.cells.card = 1) : Y = oneBox := by
  obtain ⟨⟨a,b⟩,he⟩ := Finset.card_eq_one.mp h
  have hin : (a,b) ∈ Y := by change _ ∈ Y.cells; simp [he]
  have hzero := Y.up_left_mem (Nat.zero_le a) (Nat.zero_le b) hin
  change (0,0) ∈ Y.cells at hzero
  rw [he,Finset.mem_singleton] at hzero
  exact YoungDiagram.ext (he.trans (congrArg (fun z => ({z} : Finset _)) hzero.symm))

def coloredBox {k : ℕ} (j : Fin k) : DiagramsAt k 1 :=
  ⟨fun l => if j = l then oneBox else ⊥, by classical simp [oneBox,YoungDiagram.cells_bot,apply_ite]⟩

theorem coloredBox_bijective (k : ℕ) : Function.Bijective (coloredBox (k := k)) := by
  classical
  constructor
  · intro j l he
    by_contra hn
    have hh := congrArg (fun Y : DiagramsAt k 1 => (Y.val j).cells.card) he
    simp [coloredBox,oneBox,YoungDiagram.cells_bot,(Ne.symm hn)] at hh
  · intro Y
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ l, (Y.val l).cells.card) ≠ 0 by rw [Y.property]; decide)
    have htotal := Finset.sum_erase_add Finset.univ (fun l => (Y.val l).cells.card) (Finset.mem_univ j)
    rw [Y.property] at htotal
    dsimp only at htotal
    have hone : (Y.val j).cells.card = 1 := by omega
    refine ⟨j,Subtype.ext (funext fun l => ?_)⟩
    by_cases h : j = l
    · subst l; simpa [coloredBox] using (oneBox_unique _ hone).symm
    · have hle := Finset.single_le_sum (f := fun l => (Y.val l).cells.card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase_of_ne_of_mem (Ne.symm h) (Finset.mem_univ l))
      dsimp only at hle
      have hz : (Y.val l).cells.card = 0 := by omega
      exact YoungDiagram.ext (by simpa [coloredBox,h,YoungDiagram.cells_bot] using (Finset.card_eq_zero.mp hz).symm)

theorem first_edge {k : ℕ} (d : Fin k → ℕ) (j : Fin k) :
    diagramEdges d (emptyTuple k) (coloredBox j) = d j := by
  classical
  unfold diagramEdges
  rw [Finset.sum_eq_single j]
  · simp [emptyTuple,coloredBox,oneBox,YoungDiagram.cells_bot]
  · intro l _ hl
    simp [emptyTuple,coloredBox,hl.symm,YoungDiagram.cells_bot]
  · simp

end Critical.Gaetz
