import CritGaps
import CritCancellation

/-!
# Integral critical groups of polynomial operators

We remove one common root from the first block. The remaining factors are
finite when the top value of the polynomial is strictly the largest. We
identify this finite group both with the torsion of the full cokernel and
with the quotient of the dimension kernel by the image from the **whole**
lattice.
-/

noncomputable section
namespace Critical
open Module LinearMap Polynomial Submodule Finset

variable {r n : ℕ} {p : ℕ → ℕ} {F : ℤ[X]}

/-- The polynomial `h = F - F(rn)`. -/
def centered (r n : ℕ) (F : ℤ[X]) : ℤ[X] := F - C (F.eval ((r : ℤ) * n))

/-- The second relation in the shortened block. -/
def shortRelation (r n : ℕ) (F : ℤ[X]) : ℤ[X] :=
  centered r n F /ₘ (X - C ((r : ℤ) * n))

/-- The first cyclic factor after omitting the root born in rank zero. -/
def shortPoly (p : ℕ → ℕ) (r n : ℕ) : ℤ[X] :=
  ∏ i ∈ (levels p n 0).erase 0, (X - C (rootAt r n i))

/-- The direct sum in formula (1), written as a finite product. -/
abbrev criticalBlocks (p : ℕ → ℕ) (r n : ℕ) (F : ℤ[X]) :=
  Block (shortPoly p r n) (shortRelation r n F) ×
    (∀ i : Fin (maxGap p n - 1), Block (levelPoly p r n (i.val+1)) (centered r n F))

/-- Strict top value on the rank spectrum. -/
def TopValue (r n : ℕ) (F : ℤ[X]) : Prop :=
  ∀ j : ℕ, j < n → F.eval ((r : ℤ) * j) < F.eval ((r : ℤ) * n)

theorem centered_factor (r n : ℕ) (F : ℤ[X]) :
    centered r n F = (X - C ((r : ℤ) * n)) * shortRelation r n F := by
  have h := modByMonic_add_div (centered r n F) (monic_X_sub_C ((r : ℤ) * n))
  have hd : X - C ((r : ℤ) * n) ∣ centered r n F := X_sub_C_dvd_sub_C_eval
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_sub_C _)).mpr hd, zero_add] at h
  exact h.symm

theorem first_factor (hp : p 0 = 1) (r n : ℕ) :
    levelPoly p r n 0 = (X - C ((r : ℤ) * n)) * shortPoly p r n := by
  have h : 0 ∈ levels p n 0 := by simp [gap_at_zero,hp]
  simpa only [levelPoly, shortPoly, rootAt_zero] using
    (Finset.mul_prod_erase _ (fun i => X - C (rootAt r n i)) h).symm

theorem shortPoly_eq_div (hp : p 0 = 1) (r n : ℕ) :
    shortPoly p r n = levelPoly p r n 0 /ₘ (X - C ((r : ℤ) * n)) := by
  rw [first_factor hp, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

theorem first_block (hp : p 0 = 1) (r n : ℕ) (F : ℤ[X]) :
    Nonempty (Block (levelPoly p r n 0) (centered r n F) ≃ₗ[ℤ]
      ℤ × Block (shortPoly p r n) (shortRelation r n F)) := by
  rw [first_factor hp, centered_factor]
  exact split_root _ _ _

theorem TopValue.centered_ne (h : TopValue r n F) {i : ℕ} (hi : i ≤ n) (hi₀ : i ≠ 0) :
    (centered r n F).eval (rootAt r n i) ≠ 0 := by
  rw [centered, eval_sub, eval_C, sub_ne_zero]
  exact (h (n-i) (by omega)).ne

theorem TopValue.short_ne (h : TopValue r n F) (p : ℕ → ℕ) :
    ∀ i ∈ (levels p n 0).erase 0, (shortRelation r n F).eval (rootAt r n i) ≠ 0 := by
  intro i hi
  obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
  have hq := h.centered_ne (mem_levels.mp hi).1 hne
  rw [centered_factor,eval_mul] at hq
  exact right_ne_zero_of_mul hq

theorem TopValue.tail_ne (h : TopValue r n F) (hp : p 0 = 1) (j : ℕ) :
    ∀ i ∈ levels p n (j+1), (centered r n F).eval (rootAt r n i) ≠ 0 := by
  intro i hi
  obtain ⟨hi,hg⟩ := mem_levels.mp hi
  apply h.centered_ne hi
  rintro rfl
  simp [gap_at_zero,hp] at hg

theorem criticalBlocks_finite (hp : p 0 = 1) (h : TopValue r n F) :
    Finite (criticalBlocks p r n F) := by
  letI : Finite (Block (shortPoly p r n) (shortRelation r n F)) :=
    block_finite _ _ _ (h.short_ne p)
  letI : ∀ i : Fin (maxGap p n - 1),
      Finite (Block (levelPoly p r n (i.val+1)) (centered r n F)) :=
    fun i => block_finite _ _ _ (h.tail_ne hp i.val)
  infer_instance

/-- Separate the first component of an indexed product. -/
def splitFirst {k : ℕ} (A : Fin (k+1) → Type) [∀ i, AddCommGroup (A i)] :
    (∀ i, A i) ≃ₗ[ℤ] A 0 × (∀ i : Fin k, A i.succ) where
  toFun x := (x 0,Fin.tail x)
  invFun y := Fin.cons y.1 y.2
  left_inv := Fin.cons_self_tail
  right_inv := by
    intro y
    apply Prod.ext
    · exact Fin.cons_zero (α := A) y.1 y.2
    · exact funext (Fin.cons_succ (α := A) y.1 y.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem split_blocks (hp : p 0 = 1) (r n : ℕ) (F : ℤ[X]) :
    Nonempty ((∀ i : Fin (maxGap p n), Block (levelPoly p r n i.val) (centered r n F)) ≃ₗ[ℤ]
      ℤ × criticalBlocks p r n F) := by
  obtain ⟨e⟩ := first_block hp r n F
  unfold criticalBlocks
  generalize h : maxGap p n = k
  have hpos := maxGap_pos hp n
  rw [h] at hpos
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨(splitFirst (fun i : Fin (k+1) => Block (levelPoly p r n i.val) (centered r n F))).trans
      ((e.prodCongr (LinearEquiv.refl ℤ _)).trans (LinearEquiv.prodAssoc ℤ _ _ _))⟩

section Group

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Full critical matrix, with the sign convention `F(A)I - F(W)`. -/
def criticalMatrix (W : Module.End ℤ A) (r n : ℕ) (F : ℤ[X]) : Module.End ℤ A :=
  F.eval ((r : ℤ) * n) • LinearMap.id - aeval W F

/-- Quotient the kernel of dimension by the image of the full matrix.
The inclusion of the image in the kernel is proved from the dimension identity. -/
abbrev criticalGroup (T : Module.End ℤ A) (dim : A →ₗ[ℤ] ℤ) :=
  LinearMap.ker dim ⧸ (LinearMap.range T).comap (LinearMap.ker dim).subtype

theorem criticalMatrix_eq (W : Module.End ℤ A) (r n : ℕ) (F : ℤ[X]) :
    criticalMatrix W r n F = -aeval W (centered r n F) := by
  rw [criticalMatrix, centered, map_sub, aeval_C, Algebra.algebraMap_eq_smul_one,
    Module.End.one_eq_id, neg_sub]

theorem eval_dimension {W : Module.End ℤ A} {dim : A →ₗ[ℤ] ℤ} {a : ℤ}
    (hd : ∀ x, dim (W x) = a * dim x) (f : ℤ[X]) (x : A) :
    dim (aeval W f x) = f.eval a * dim x := by
  induction f using Polynomial.induction_on with
  | C c => rw [apply_const, map_smul, smul_eq_mul, eval_C]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, hp, hq, eval_add, add_mul]
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, map_mul, aeval_X, Module.End.mul_apply, hd, ih,
      eval_mul (p := X), eval_X, mul_assoc]

theorem criticalMatrix_range {W : Module.End ℤ A} {dim : A →ₗ[ℤ] ℤ}
    (hd : ∀ x, dim (W x) = (r : ℤ) * n * dim x) (F : ℤ[X]) :
    LinearMap.range (criticalMatrix W r n F) ≤ LinearMap.ker dim := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker, criticalMatrix, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_smul, smul_eq_mul, eval_dimension hd, sub_self]

theorem finite_torsion [Finite B] (x : B) : x ∈ Submodule.torsion ℤ B := by
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨(addOrderOf x : ℤ), mem_nonZeroDivisors_of_ne_zero
    (Int.ofNat_ne_zero.mpr (addOrderOf_pos x).ne')⟩, ?_⟩
  change (addOrderOf x : ℤ) • x = 0
  rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]

theorem torsion_maps_zero {C : Type} [AddCommGroup C] [NoZeroSMulDivisors ℤ C]
    (f : A →ₗ[ℤ] C) {x : A} (hx : x ∈ Submodule.torsion ℤ A) : f x = 0 := by
  obtain ⟨d,hd⟩ := (Submodule.mem_torsion_iff (f x)).mp (map_torsion f x hx)
  exact (smul_eq_zero.mp (show (d : ℤ) • f x = 0 from hd)).resolve_left
    (nonZeroDivisors.ne_zero d.property)

/-- Identify the torsion subgroup after splitting the free summand. -/
theorem torsion_of_split [Finite B] (e : A ≃ₗ[ℤ] ℤ × B) :
    Nonempty (Submodule.torsion ℤ A ≃ₗ[ℤ] B) := by
  let f := (LinearMap.snd ℤ ℤ B).comp (e.toLinearMap.comp (Submodule.torsion ℤ A).subtype)
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    apply e.injective
    change e x.val = e 0
    rw [map_zero]
    exact Prod.ext (torsion_maps_zero ((LinearMap.fst ℤ ℤ B).comp e.toLinearMap) x.property) hx
  have hs : Function.Surjective f := by
    intro y
    have h := map_torsion (e.symm.toLinearMap.comp (LinearMap.inr ℤ ℤ B)) y (finite_torsion y)
    refine ⟨⟨_,h⟩, ?_⟩
    change (e (e.symm (0,y))).2 = y
    rw [LinearEquiv.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩⟩

/-- Any nonzero integral dimension functional annihilating the matrix cuts
out precisely the finite part of this cokernel. -/
theorem critical_of_split [Finite B] {T : Module.End ℤ A} {dim : A →ₗ[ℤ] ℤ}
    (e : Coker T ≃ₗ[ℤ] ℤ × B) (hd : dim ≠ 0) (hT : LinearMap.range T ≤ LinearMap.ker dim) :
    Nonempty (criticalGroup T dim ≃ₗ[ℤ] B) := by
  let q := (LinearMap.range T).mkQ
  let g := ((LinearMap.range T).liftQ dim hT).comp e.symm.toLinearMap
  have hq : ∀ x, g (e (q x)) = dim x := by
    intro x
    rw [show g (e (q x)) = _ from LinearMap.comp_apply _ _ _, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rfl
  have hg : ∀ y : ℤ × B, g y = y.1 * g (1,0) := by
    rintro ⟨a,b⟩
    have hz : g (0,b) = 0 :=
      torsion_maps_zero (g.comp (LinearMap.inr ℤ ℤ B)) (finite_torsion b)
    have he : (a,b) = a • ((1,0) : ℤ × B) + (0,b) := by simp
    rw [he, map_add, map_smul, hz, add_zero, smul_eq_mul]
    simp
  have hn : g (1,0) ≠ 0 := by
    intro h
    apply hd
    apply LinearMap.ext
    intro x
    rw [← hq, hg, h, mul_zero, LinearMap.zero_apply]
  have hker : ∀ x, dim x = 0 ↔ (e (q x)).1 = 0 := by
    intro x
    rw [← hq, hg, mul_eq_zero, or_iff_left hn]
  let f := q.comp (LinearMap.ker dim).subtype
  let l := (LinearMap.snd ℤ ℤ B).comp (e.toLinearMap.comp f)
  have hl : LinearMap.ker l = (LinearMap.range T).comap (LinearMap.ker dim).subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
    change (e (q x.val)).2 = 0 ↔ q x.val = 0
    constructor
    · intro h
      exact e.injective (by rw [map_zero]; exact Prod.ext ((hker _).mp x.property) h)
    · intro h
      rw [h,map_zero]; rfl
  have hs : Function.Surjective l := by
    intro y
    obtain ⟨x,hx⟩ := (LinearMap.range T).mkQ_surjective (e.symm (0,y))
    have he : e (q x) = (0,y) := (congrArg e hx).trans (e.apply_symm_apply _)
    refine ⟨⟨x, (hker x).mpr (by rw [he])⟩, ?_⟩
    change (e (q x)).2 = y
    rw [he]
  exact ⟨(Submodule.quotEquivOfEq _ _ hl.symm).trans (l.quotKerEquivOfSurjective hs)⟩

end Group

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M r)

/-- The full cokernel has one additional integer generator. -/
theorem full_critical (h₀ : ranks M 0 = 1) (n : ℕ) (F : ℤ[X]) :
    Nonempty (Coker (criticalMatrix (S.W n) r n F) ≃ₗ[ℤ] ℤ × criticalBlocks (ranks M) r n F) := by
  have h : LinearMap.range (criticalMatrix (S.W n) r n F) =
      LinearMap.range (aeval (S.W n) (centered r n F)) := by
    rw [criticalMatrix_eq, LinearMap.range_neg]
  exact ⟨(Submodule.quotEquivOfEq _ _ h).trans
    ((S.blocks h₀ n (centered r n F)).some.trans (split_blocks h₀ r n F).some)⟩

/-- Formula (1) for the torsion of the full cokernel. -/
theorem critical (h₀ : ranks M 0 = 1) (h : TopValue r n F) :
    Nonempty (Submodule.torsion ℤ (Coker (criticalMatrix (S.W n) r n F)) ≃ₗ[ℤ]
      criticalBlocks (ranks M) r n F) := by
  letI := criticalBlocks_finite h₀ h
  exact torsion_of_split (S.full_critical h₀ n F).some

/-- Formula (1) for the quotient of the augmentation kernel by the full image. -/
theorem critical_dimension (h₀ : ranks M 0 = 1) (h : TopValue r n F)
    (dim : M n →ₗ[ℤ] ℤ) (hd : dim ≠ 0)
    (hdim : ∀ x, dim (S.W n x) = (r : ℤ) * n * dim x) :
    Nonempty (criticalGroup (criticalMatrix (S.W n) r n F) dim ≃ₗ[ℤ]
      criticalBlocks (ranks M) r n F) := by
  letI := criticalBlocks_finite h₀ h
  exact critical_of_split (S.full_critical h₀ n F).some hd (criticalMatrix_range hdim F)

end System
end Critical
