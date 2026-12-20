import TorsionCyclic
import TorsionDot

/-!
# All elementary cases

For each `s ≤ k` the specified subgroup is `C_p^k` and the ambient group is
`C_{p²}^s × C_p^{2k-2s}`. We compute the rank of the dot product on the
modular kernel from the actual realized group.
-/

namespace TorsionRealization
noncomputable section
open Function Matrix

/-- Splitting a finite power additively into two consecutive parts. -/
def splitPower (A : Type*) [AddCommGroup A] {n a b : ℕ} (h : n = a + b) :
    (Fin n → A) ≃+ (Fin a → A) × (Fin b → A) := by
  subst n
  exact {
    toEquiv := (finSumFinEquiv.symm.arrowCongr (Equiv.refl A)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
    map_add' := fun _ _ => rfl }

abbrev ElementaryG (p k s : ℕ) :=
  (Fin s → ZMod (p ^ 2)) × (Fin (2 * k - 2 * s) → ZMod p)

variable (p k s : ℕ) [NeZero p]

private def elementaryEvenSplit :
    (Fin (2 * k - 2 * s) → ZMod p) ≃+
      (Fin (k - s) → ZMod p) × ((Fin (k - s) → ZMod p) →+ QZ) :=
  (splitPower (ZMod p) (by omega : 2 * k - 2 * s = k - s + (k - s))).trans
    ((AddEquiv.refl _).prodCongr (dual_equiv _).some.symm)

/-- The product of `s` cyclic targets and `k-s` hyperbolic pairs. -/
def elementary : Marked (ElementaryG p k s) :=
  (Marked.pi fun _ : Fin s => squareCyclic p (NeZero.pos p)).prod
    ((hyperbolic (Fin (k - s) → ZMod p)).pull (elementaryEvenSplit p k s))

/-- Its specified subgroup is elementary of rank `k`. -/
def elementaryMark (hs : s ≤ k) : (elementary p k s).H ≃+ (Fin k → ZMod p) := by
  let X := fun _ : Fin s => squareCyclic p (NeZero.pos p)
  let Y := hyperbolic (Fin (k - s) → ZMod p)
  let e := elementaryEvenSplit p k s
  let f := (Marked.piMark X).trans (AddEquiv.piCongrRight fun _ =>
    squareCyclicMark p (NeZero.pos p))
  let g := (Y.pullIsometry e).markEquiv.trans (hyperbolicMark _)
  exact ((Marked.prodMark (Marked.pi X) (Y.pull e)).trans (f.prodCongr g)).trans
    (splitPower (ZMod p) (by omega : k = s + (k - s))).symm

/-- Reduction of a square-order factor. -/
def squareReduction (p : ℕ) : ZMod (p ^ 2) →+ ZMod p :=
  (ZMod.castHom (show p ∣ p ^ 2 by rw [sq]; exact dvd_mul_right _ _) (ZMod p)).toAddMonoidHom

theorem squareReduction_surjective (p : ℕ) : Surjective (squareReduction p) :=
  ZMod.castHom_surjective (show p ∣ p ^ 2 by rw [sq]; exact dvd_mul_right _ _)

@[simp] theorem squareReduction_int (p : ℕ) (z : ℤ) :
    squareReduction p (z : ZMod (p ^ 2)) = (z : ZMod p) :=
  map_intCast (ZMod.castHom (show p ∣ p ^ 2 by rw [sq]; exact dvd_mul_right _ _) (ZMod p)) _

theorem squareReduction_zero (x : ZMod (p ^ 2)) :
    squareReduction p x = 0 ↔ p • x = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [squareReduction_int, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, sq,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (NeZero.ne p))]

/-- The image under multiplication by `p` of an elementary target. -/
def elementaryMultiple {G : Type*} [AddCommGroup G] {s t : ℕ}
    (e : G ≃+ (Fin s → ZMod (p ^ 2)) × (Fin t → ZMod p)) :
    (times p G).range ≃+ (Fin s → ZMod p) := by
  let proj := ((squareReduction p).compLeft (Fin s)).comp
    ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom)
  have hproj (g : G) (i : Fin s) : proj g i = squareReduction p ((e g).1 i) := rfl
  have hs : Surjective proj := by
    intro y
    choose x hx using fun i => squareReduction_surjective p (y i)
    obtain ⟨g, hg⟩ := e.surjective (x, 0)
    exact ⟨g, funext fun i => by rw [hproj, hg]; exact hx i⟩
  refine commonEquiv (times p G).rangeRestrict (times p G).rangeRestrict_surjective proj hs ?_
  intro g
  have hz : p • (e g).2 = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  rw [← Subtype.coe_inj]
  change p • g = 0 ↔ proj g = 0
  rw [← e.injective.eq_iff (a := p • g) (b := 0), map_nsmul, map_zero, Prod.ext_iff]
  change p • (e g).1 = 0 ∧ p • (e g).2 = 0 ↔ proj g = 0
  rw [hz, eq_self_iff_true, and_true]
  exact (funext_iff.trans (forall_congr' fun i => (squareReduction_zero p _).symm)).trans
    funext_iff.symm

variable {B V : Type*} [Fintype B] [Fintype V] (C : Matrix B V ℤ) (hC : Injective C.mulVecLin)

/-- The first cokernel inherits its claimed type from the marked subgroup. -/
def elementaryTor (hs : s ≤ k) (f : Isometry (gramMarked C hC) (elementary p k s)) :
    TorCok C ≃+ (Fin k → ZMod p) :=
  (((torCokTranspose C hC).trans (markEquiv C hC)).trans f.markEquiv).trans
    (elementaryMark p k s hs)

/-- The dimension of the modular kernel and the rank of its restricted dot
pairing are exactly the two elementary parameters. -/
theorem elementary_ranks [Fact p.Prime] (hs : s ≤ k)
    (f : Isometry (gramMarked C hC) (elementary p k s)) :
    Module.finrank (ZMod p) (modKernel p C) = k ∧ kernelDotRank p C = s := by
  let e := elementaryTor p k s C hC hs f
  have ht (t : TorCok C) : p • t = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  constructor
  · let u : AddSubgroup.torsionBy (TorCok C) (p : ℤ) ≃+ TorCok C := {
      toFun := Subtype.val
      invFun := fun x => ⟨x, AddSubgroup.torsionBy.nsmul_iff.2 (ht x)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
    let E := ((kernelEquivTorsion p C hC (NeZero.pos p)).trans u).trans e
    rw [zmod_finrank_equiv E, Module.finrank_pi, Fintype.card_fin]
  · let E := (kernelDotEquiv p C hC ht (NeZero.pos p)).trans (elementaryMultiple p f.toAddEquiv)
    rw [kernelDotRank, zmod_finrank_equiv E, Module.finrank_pi, Fintype.card_fin]

end
end TorsionRealization
