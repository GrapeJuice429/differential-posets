import SmallExact
import TorsionReduced
import SpreadTable
import MarkedParity

/-! # Consequences on the actual cover orders and signed compressions -/
open TorsionRealization Differential Matrix Finset
open scoped Classical
noncomputable section
namespace TorsionRealization.Checks

variable {r : ℕ} {p : ℕ → ℕ} {X : Type*} [PartialOrder X]

theorem raw_parity (o : Ordinary r p X)
    (short : ∀ j, (univ.filter fun i => o.level 1 i ⋖ o.level 2 j).card ≤ 2)
    {m : ℕ} (d : 4 ∣ m) (q : Cok (upZ o 2)ᵀ →+ ZMod m)
    (w : Fin (p 2) → ℤ) (lift : ∀ v, (w v : ZMod m) = q (cls (upZ o 2) v)) :
    (2 : ℕ) • (∑ v, cls (upZ o 2) v) = 0 ∧
    Even (∑ v, w v) ∧ Even (w ⬝ᵥ w) := by
  apply ordinary_parity o _ d q w lift
  intro j
  have h : (Small.ofPrefix (ordinary_prefix o)).line j =
      univ.filter fun i => o.level 1 i ⋖ o.level 2 j := by
    ext i
    simp [upZ,incidence]
  rw [h]; exact short j

theorem raw_weight (o : Ordinary r p X) (a : Fin (p 2) → ZMod 2)
    (h : (modMat 2 (upZ o 2)) *ᵥ a = 0) :
    8 ∣ r * (univ.filter fun j => a j ≠ 0).card := by
  have s := (Small.solution_kernel_iff (ordinary_prefix o) 2 a).mpr h
  convert s.binary_weight using 1
  congr 2
  ext i
  simp

theorem no_torsion (o : Ordinary r p X)
    (k : r ≤ 7 ∨ r = 9 ∨ r = 11) :
    Subsingleton (TorCok (upZ o 2)) ∧ Subsingleton (TorCok (upZ o 2 * (upZ o 2)ᵀ)) := by
  rcases ordinary_classification_below_twelve o (by omega) with h|⟨h,_⟩
  · exact h
  omega

theorem no_quartic_T (o : Ordinary r p X) (k : r ≤ 12)
    (x : TorCok (upZ o 2)) (h : (4 : ℕ) • x = 0) : (2 : ℕ) • x = 0 := by
  rcases k.eq_or_lt with rfl|hr
  · have t := (ordinary_prefix o).twelve_six x
    rw [show 6 = 4+2 by decide,add_smul,h,zero_add] at t
    exact t
  exact (ordinary_prefix o).below_twelve_twice hr x

theorem eight_no_negative (o : Ordinary 8 p X) :
    ¬Nonempty (Isometry (ordinaryMarked o) (squareCyclic 2 (by decide)).negate) := by
  rintro ⟨f⟩
  let e : Cok (upZ o 2)ᵀ ≃+ ZMod 2 :=
    ((markEquiv _ (ordinary_prefix o).injective).trans f.markEquiv).trans (squareCyclicMark 2 (by decide))
  rcases (ordinary_prefix o).eight_pairing e with ⟨_,⟨g⟩⟩|⟨_,⟨g⟩⟩
  · have bad := (RankOne.residue_classification (RankOne.plane_residue 0)
        RankOne.negative_residue).mp ⟨g.symm.trans f⟩
    exact (by decide : ((2 * 0 : ℤ) : ZMod 4) ≠ -1) bad
  · have bad := (RankOne.residue_classification RankOne.positive_residue
        RankOne.negative_residue).mp ⟨g.symm.trans f⟩
    exact (by decide : (1 : ZMod 4) ≠ -1) bad

theorem ten_actual (o : Ordinary 10 p X) (e : TorCok (upZ o 2) ≃+ ZMod 2) :
    Nonempty (Isometry (ordinaryMarked o) (hyperbolic (ZMod 2))) := by
  obtain ⟨f⟩ := (ordinary_prefix o).ten_pairing
    ((torCokTranspose _ (ordinary_prefix o).injective).symm.trans e)
  exact ⟨f.trans (RankOne.hyperbolicIso 2)⟩

theorem twelve_actual (o : Ordinary 12 p X) (e : TorCok (upZ o 2) ≃+ ZMod 3) :
    Nonempty (Isometry (ordinaryMarked o) (hyperbolic (ZMod 3))) := by
  obtain ⟨f⟩ := (ordinary_prefix o).twelve_ternary_pairing
    ((torCokTranspose _ (ordinary_prefix o).injective).symm.trans e)
  exact ⟨f.trans (RankOne.hyperbolicIso 3)⟩

theorem zero_parameter :
    ¬∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X), Nonempty (Ordinary 0 p X) := by
  rintro ⟨_,_,_,⟨o⟩⟩
  exact (Nat.lt_irrefl _ o.positive)

theorem all_four_actual (k : 16 ≤ r) (h : 8 ∣ r) :
    ∃ p, ∀ j : ZMod 4, ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧ RankOne.HasResidue (ordinaryMarked o) j := by
  obtain ⟨p,hp⟩ := binary_same_ranks k h
  refine ⟨p,?_⟩
  intro j
  obtain ⟨G,g,Y,y⟩ := RankOne.all_binary_residues j
  have ys := y
  obtain ⟨q,_⟩ := ys
  let e := q.coords.trans (RankOne.unitCoords 2).symm
  obtain ⟨Z,t,o,u,⟨f⟩⟩ := hp Y e
  exact ⟨Z,t,o,u,y.map f.symm⟩

namespace Spread
open Table64

def Actual (p : ℕ → ℕ) (H : Type) [AddCommGroup H] : Prop :=
  ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary 64 p X),
    Nonempty (TorCok (upZ o 2) ≃+ H) ∧ Nonempty (TorCok (upZ o 2 * (upZ o 2)ᵀ) ≃+ H × H)

theorem extract {H : Type} [AddCommGroup H] [Finite H] {π : A →+ H} {x y : A}
    {L : Layout plane} (k : Row L π x y) : Actual L.sizes H := by
  obtain ⟨_,M,_,_,_,_,_,_,_,_,_,X,o,g,_,_,_,_,_,_,_,⟨u⟩,⟨v⟩⟩ := k
  exact ⟨X,o,g,⟨u.trans (hyperbolicMark H)⟩,
    ⟨v.toAddEquiv.trans ((AddEquiv.refl _).prodCongr (dual_equiv H).some)⟩⟩

theorem all_five : ∃ p, p 0 = 1 ∧ p 1 = 64 ∧ p 2 = 2144 ∧ p 3 = 53760 ∧
    Actual p (ZMod 4 × ZMod 2) ∧ Actual p (ZMod 4) ∧ Actual p (ZMod 2 × ZMod 2) ∧
    Actual p (ZMod 2) ∧ Actual p (ZMod 1) := by
  obtain ⟨L,_,⟨a,b,c,d⟩,i,j,k,l,m⟩ := five_examples
  exact ⟨L.sizes,a,b,c,d,extract i,extract j,extract k,extract l,extract m⟩

end Spread

namespace Eliminate
open TorsionRealization.Compression
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] (C : Matrix B V ℤ)

omit [Fintype B] in
theorem signed_images (i : V) :
    (Forest.projection C).mulVecLin (Pi.single i 1) = 0 ∨
      ∃ a, (Forest.projection C).mulVecLin (Pi.single i 1) = Pi.single a 1 ∨
        (Forest.projection C).mulVecLin (Pi.single i 1) = -Pi.single a 1 := by
  rw [Forest.projection_basis]
  exact Forest.signed C i

theorem all_pinned (h : Function.Injective C.mulVecLin) (z : ∀ v, Forest.pin C v) :
    Subsingleton (TorCok C) ∧ Subsingleton (TorCok (C * Cᵀ)) := by
  haveI : IsEmpty (Forest.Retained C) := ⟨fun a => a.2.2 (z a.1)⟩
  obtain ⟨S,_,⟨e⟩,⟨f⟩,_⟩ := Forest.reduced h
  have cokzero {I : Type} [Fintype I] [IsEmpty I] (M : Matrix I I ℤ)
      (a b : Cok M) : a = b := by
    obtain ⟨u,rfl⟩ := cokMk_surjective M a
    obtain ⟨v,rfl⟩ := cokMk_surjective M b
    exact congrArg _ (Subsingleton.elim u v)
  exact ⟨⟨fun _ _ => e.injective (cokzero _ _ _)⟩,
    ⟨fun _ _ => f.injective (cokzero _ _ _)⟩⟩

end Eliminate

end TorsionRealization.Checks
end
