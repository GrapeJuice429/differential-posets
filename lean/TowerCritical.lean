import TowerAction
import CritOrder

/-!
# Theorem 1 for wreath products and for every infinite dual tower

The critical group is defined directly on the representation ring as
the dimension kernel modulo the image of tensor multiplication on
the whole ring. Its explicit isomorphism type depends only on the
group order, the number of conjugacy classes, the rank and the words.
-/

noncomputable section
namespace Critical
open Gaetz Virtual Polynomial
open scoped Classical

namespace Virtual
variable {A : Type} [Group A] [Fintype A]

/-- The operator of multiplication by the virtual representation
`(dim x)·1 - x`. -/
def laplacian (x : Virtual A) : Module.End ℤ (Virtual A) :=
  mulBy (dimension x • unit A - x)

/-- The integral representation critical group. -/
abbrev K (x : Virtual A) := criticalGroup (laplacian x) dimension

theorem laplacian_eq (x : Virtual A) :
    laplacian x = dimension x • LinearMap.id - mulBy x := by
  apply LinearMap.ext
  intro y
  apply character_injective
  rw [laplacian,character_mulBy,map_sub,map_smul,character_unit,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,character_mulBy,
    sub_mul,smul_mul_assoc,one_mul]

theorem range_laplacian (x : Virtual A) :
    LinearMap.range (laplacian x) ≤ LinearMap.ker dimension := by
  rintro _ ⟨y,rfl⟩
  rw [LinearMap.mem_ker,laplacian_eq,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,map_sub,map_smul,smul_eq_mul,dimension_mulBy,sub_self]

theorem trivial_summand (x : Virtual A) (a : ℤ) :
    laplacian (x + a • unit A) = laplacian x := by
  rw [laplacian,laplacian,map_add,map_smul,dimension_unit,smul_eq_mul,mul_one,add_smul,
    add_sub_add_right_eq_sub]

end Virtual

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r n : ℕ}

namespace DualTower
variable (T : DualTower i r) (w : WordSum n)

theorem laplacian_eq :
    laplacian (T.V w) = criticalMatrix (T.system.W n) r n (w.poly r) := by
  rw [Virtual.laplacian_eq,T.V_dimension,T.V_action,WordSum.run_eq_aeval,criticalMatrix]

theorem critical_group :
    Nonempty (K (T.V w) ≃ₗ[ℤ]
      criticalBlocks (Young.ranks (Nat.card (ConjClasses (G 1)))) r n (w.poly r)) := by
  unfold K
  rw [T.laplacian_eq,← T.ranks_eq]
  exact T.system.critical_dimension T.rank_zero (w.strict_top T.positive) dimension
    (dimension_ne_zero _) T.dimension_W

theorem full_cokernel :
    Nonempty (Coker (laplacian (T.V w)) ≃ₗ[ℤ]
      ℤ × criticalBlocks (Young.ranks (Nat.card (ConjClasses (G 1)))) r n (w.poly r)) := by
  rw [T.laplacian_eq,← T.ranks_eq]
  exact T.system.full_critical T.rank_zero _ _

theorem critical_is_torsion :
    Nonempty (K (T.V w) ≃ₗ[ℤ] Submodule.torsion ℤ (Coker (laplacian (T.V w)))) := by
  have he := T.critical_group w
  rw [← T.ranks_eq] at he
  have ht := T.system.critical T.rank_zero
    (show TopValue r n (w.poly r) from w.strict_top T.positive)
  rw [← T.laplacian_eq] at ht
  exact ⟨he.some.trans ht.some.symm⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem full_split : Nonempty (Coker (laplacian (T.V w)) ≃ₗ[ℤ] ℤ × K (T.V w)) :=
  ⟨(T.full_cokernel w).some.trans
    ((LinearEquiv.refl ℤ ℤ).prodCongr (T.critical_group w).some.symm)⟩

theorem critical_finite : Finite (K (T.V w)) := by
  letI := criticalBlocks_finite (Young.ranks_zero (Nat.card (ConjClasses (G 1))))
    (show TopValue r n (w.poly r) from w.strict_top T.positive)
  exact Finite.of_equiv _ (T.critical_group w).some.toEquiv.symm

theorem order :
    Fintype.card (G n) * Nat.card (K (T.V w)) =
      ∏ j ∈ Finset.range n, ((w.poly r).eval ((r : ℤ) * n) -
        (w.poly r).eval ((r : ℤ) * j)).natAbs ^
        gap (Young.ranks (Nat.card (ConjClasses (G 1)))) (n-j) := by
  rw [tower_order T.bottom T.injective (ringDual_iff.mp T.relation),
    Nat.card_congr (T.critical_is_torsion w).some.toEquiv,T.laplacian_eq,← T.ranks_eq]
  exact T.system.critical_order T.rank_zero T.positive (w.strict_top T.positive)

end DualTower

namespace Standard
variable (H : Type) [Group H] [Fintype H] (w : WordSum n)

abbrev V := (tower H).V w

/-- The representation in Theorem 1 has the asserted dimension and is faithful. -/
theorem faithful :
    ∃ (d : ℕ) (ρ : Wreath H n →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      (d : ℤ) = (w.poly (Fintype.card H)).eval ((Fintype.card H : ℤ) * n) ∧
        Function.Injective ρ ∧
        ∀ g, character (V H w) g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ) :=
  (tower H).V_faithful w

theorem dimension_eq :
    dimension (V H w) = (w.poly (Fintype.card H)).eval ((Fintype.card H : ℤ) * n) :=
  (tower H).V_dimension w

/-- Formula (1) in terms of the order and number of conjugacy classes of the base. -/
theorem critical_group :
    Nonempty (K (V H w) ≃ₗ[ℤ] criticalBlocks (Young.ranks (Nat.card (ConjClasses H)))
      (Fintype.card H) n (w.poly (Fintype.card H))) := by
  rw [← colors H]
  exact (tower H).critical_group w

theorem full_cokernel : Nonempty (Coker (laplacian (V H w)) ≃ₗ[ℤ] ℤ × K (V H w)) :=
  (tower H).full_split w

theorem critical_is_torsion :
    Nonempty (K (V H w) ≃ₗ[ℤ] Submodule.torsion ℤ (Coker (laplacian (V H w)))) :=
  (tower H).critical_is_torsion w

theorem order_formula :
    Fintype.card H ^ n * n.factorial * Nat.card (K (V H w)) =
      ∏ j ∈ Finset.range n, ((w.poly (Fintype.card H)).eval ((Fintype.card H : ℤ) * n) -
        (w.poly (Fintype.card H)).eval ((Fintype.card H : ℤ) * j)).natAbs ^
        gap (Young.ranks (Nat.card (ConjClasses H))) (n-j) := by
  rw [← order H n,← colors H]
  exact (tower H).order w

/-- This includes pairs with different character degrees and branching multiplicities. -/
theorem depends_only (B : Type) [Group B] [Fintype B]
    (hr : Fintype.card H = Fintype.card B)
    (hc : Nat.card (ConjClasses H) = Nat.card (ConjClasses B)) :
    Nonempty (K (V H w) ≃ₗ[ℤ] K (V B w)) := by
  have h := critical_group H w
  rw [hr,hc] at h
  exact ⟨h.some.trans (critical_group B w).some.symm⟩

end Standard
end Critical
