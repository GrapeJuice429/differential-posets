import DesignFieldTemplate
import DesignFieldPrime

/-!
# Complete designs and disjoint copies of a prescribed missing graph

Start with as many marked starters as there are marked vertices. The
color of a difference to a translation vertex is the ordered pair of
its marked vertex and its translation index. This makes all deleted
copies vertex-disjoint and puts exactly half of the nonzero field
elements in them.
-/

noncomputable section
namespace TorsionRealization.Design
open Finset Palette
open scoped Classical

namespace Palette.Marked
variable {F V I : Type} [Field F] [Fintype F] [LinearOrder V] [Fintype V]
    [Fintype I] {R : I → I → Prop} {d : ℕ} {G : V → V → Prop}
    {P : Palette F (I × Edge G)} (D : Starter P Unit I G) (y : I → Edge G → F)
    (s : I) (m : I ↪ V)

abbrev HoleIndex (P : Palette F (I × Edge G)) := ↥P.scales × Edge G

def select (j : HoleIndex P) : P.Source I Unit :=
  (s,j.1,-(j.1.val * y s j.2),())

def markedPoint (a : HoleIndex P × I) : F × Unit :=
  D.place (select y s a.1) (m a.2)

theorem markedPoint_fst (a : HoleIndex P × I) :
    (markedPoint D y s m a).1 = a.1.1.val * (D.label s (m a.2) - y s a.1.2) := by
  simp [markedPoint,Starter.place,select,mul_add,sub_eq_add_neg]

theorem markedPoint_injective (hy :
    ∀ i j, P.color (D.label s (m i) - y s j) = (i,j) ∧ D.label s (m i) ≠ y s j) :
    Function.Injective (markedPoint D y s m) := by
  have hc (a : HoleIndex P × I) : P.color (markedPoint D y s m a).1 = (a.2,a.1.2) := by
    rw [markedPoint_fst,P.same_scale (P.mem_scales.mp a.1.1.property).1,(hy _ _).1]
  rintro ⟨⟨a,j⟩,i⟩ ⟨⟨b,k⟩,l⟩ he
  have hp := hc ((a,j),i)
  rw [he,hc] at hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (l,k) = (i,j) from hp)
  have hh := congrArg Prod.fst he
  rw [markedPoint_fst,markedPoint_fst] at hh
  have hab : a = b := Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr (hy _ _).2) hh)
  rw [hab]

theorem half (hy :
    ∀ i j, P.color (D.label s (m i) - y s j) = (i,j) ∧ D.label s (m i) ≠ y s j)
    (hG : Has d G) (hA : Has d (fun x y => G x y ∧ ¬ along m R x y))
    (hR : ∀ x y, along m R x y → G x y) :
    HalfCovered d (Fintype.card F - 1) R := by
  let e : HoleIndex P × I ↪ F × Unit := ⟨_,markedPoint_injective D y s m hy⟩
  refine ⟨F × Unit,HoleIndex P,inferInstance,inferInstance,e,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_unit,mul_one,Nat.sub_add_cancel Fintype.card_pos]
  · rw [← P.size_eq,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
    ring
  apply (D.remove hG hA hR (select y s)).mono_eq
  intro x z
  have he := holes_iff (R := R) (fun j => D.place (select (P := P) y s j)) m e
    (fun _ _ => rfl) x z
  rw [he]
  exact and_congr (not_congr ⟨fun h => Prod.ext h (Subsingleton.elim _ _),
    fun h => congrArg _ h⟩) Iff.rfl

end Palette.Marked

variable {I : Type} [Fintype I] [Nonempty I] {R : I → I → Prop}

/-- One size works both for the complete graph and for deletion of the
prescribed copies on exactly half of the ordinary vertices. -/
theorem field_remove (d : ℕ) (hd : 3 ≤ d) (A : Absorber d R) (M : ℕ) (hM : 0 < M) :
    ∃ g : ℕ, 0 < g ∧ M ∣ g ∧ Has d (fun x y : Fin (g+1) => x ≠ y) ∧ HalfCovered d g R := by
  obtain ⟨V,fin,m,G,⟨u,v,huv⟩,hG,hA,hR⟩ := nonempty_template hd A
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  haveI : Nonempty (Edge G) := by
    obtain ⟨_,_,he⟩ := hG
    obtain ⟨e,_⟩ := Edge.orient (fun x y h => ((he x y).mpr h).1)
      (fun x y h => (he y x).mp ((he x y).mpr h).symm) huv
    exact ⟨e⟩
  obtain ⟨F,field,ff,P,hq,hm⟩ :=
    available (I × Edge G) M hM (bound (Marked.Domain G) (I × Edge G) + 1)
  obtain ⟨D,y,hy⟩ := Marked.starter m G P hG (by omega)
  let g := Fintype.card F - 1
  refine ⟨g,by unfold g; omega,hm,?_,
    Marked.half D y (Classical.arbitrary I) m (hy _) hG hA hR⟩
  let e : F ≃ Fin (g+1) := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; unfold g; omega)
  apply (D.full hG).transfer ((Equiv.prodUnique F Unit).trans e)
  intro x y
  exact not_congr e.injective.eq_iff.symm

end TorsionRealization.Design
