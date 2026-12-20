import DesignFullDefs
import DesignFullFieldGrid
import DesignFieldPrime

/-!
# Removing copies on all nonzero points of a field

On one sheet translate a row by −h y and a column by h y. A marked
cell of label x gives the points h (x − y) and −h (x − y). Their
common color recovers the cell and translation site. The choice of
scale representatives then recovers both the sign and the scale.
-/

noncomputable section
namespace TorsionRealization.Design
open Palette
open scoped Classical

namespace Palette.Grid
variable {F C : Type} [Field F] [Fintype F] [Fintype C]

theorem signed_mem (P : Palette F C) (b : Bool) (h : ↥P.scales) : signed b h.val ∈ P.H := by
  have hh := (P.mem_scales.mp h.property).1
  cases b
  · exact hh
  exact P.neg _ hh

theorem signed_unique (P : Palette F C) {b c : Bool} {h k : ↥P.scales}
    (he : signed b h.val = signed c k.val) : b = c ∧ h = k := by
  cases b <;> cases c
  · exact ⟨rfl,Subtype.ext he⟩
  · exact (P.not_opposite h.property k.property he).elim
  · exact (P.not_opposite k.property h.property he.symm).elim
  exact ⟨rfl,Subtype.ext (neg_injective he)⟩

variable {I V : Type} [Fintype I] [LinearOrder V] [Fintype V]
    {d : ℕ} {R : I → I → Prop} {G : V → V → Prop} {P : Palette F (Color I G)}
    (D : Starter P Unit (Index I) G) (s : I) (m : I ↪ V) (x : I × I → F) (y : Shift G → F)

abbrev HoleIndex (P : Palette F (Color I G)) := Bool × I × ↥P.scales × Shift G

def select (a : HoleIndex P) : P.Source (Index I) Unit :=
  ((s,a.2.1,a.1),a.2.2.1,-(signed a.1 a.2.2.1.val * y a.2.2.2),())

def markedPoint (a : HoleIndex P × I) : F × Unit :=
  D.place (select s y a.1) (m a.2)

theorem markedPoint_fst
    (hx : ∀ b i j, D.label (s,i,b) (m j) = signed b (x (turn b (i,j))))
    (b : Bool) (i j : I) (h : ↥P.scales) (t : Shift G) :
    (markedPoint D s m y ((b,i,h,t),j)).1 = signed b h.val * (x (turn b (i,j)) - y t) := by
  change h.val * D.label (s,i,b) (m j) + -(signed b h.val * y t) = _
  rw [hx,mul_sub,sub_eq_add_neg]
  cases b
  · rfl
  simp [signed]

theorem markedPoint_injective
    (hx : ∀ b i j, D.label (s,i,b) (m j) = signed b (x (turn b (i,j))))
    (hy : ∀ p t, P.color (x p - y t) = ((p.1,p.2,t.1),t.2) ∧ x p ≠ y t) :
    Function.Injective (markedPoint D s m y) := by
  rintro ⟨⟨b,i,h,t⟩,j⟩ ⟨⟨c,u,k,w⟩,v⟩ he
  have hp := congrArg Prod.fst he
  rw [markedPoint_fst D s m x y hx,markedPoint_fst D s m x y hx] at hp
  have hc := congrArg P.color hp
  rw [P.same_scale (signed_mem P b h),P.same_scale (signed_mem P c k),
    (hy _ _).1,(hy _ _).1] at hc
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hc
  obtain ⟨hr,h'⟩ := Prod.mk.inj h₁
  obtain ⟨hl,ht⟩ := Prod.mk.inj h'
  have hcell : turn b (i,j) = turn c (u,v) := Prod.ext hr hl
  have hshift : t = w := Prod.ext ht h₂
  rw [hcell,hshift] at hp
  obtain ⟨rfl,rfl⟩ := signed_unique P (mul_right_cancel₀ (sub_ne_zero.mpr (hy _ _).2) hp)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (turn_injective b hcell)
  rw [hshift]

theorem full
    (hx : ∀ b i j, D.label (s,i,b) (m j) = signed b (x (turn b (i,j))))
    (hy : ∀ p t, P.color (x p - y t) = ((p.1,p.2,t.1),t.2) ∧ x p ≠ y t)
    (hG : Has d G) (hA : Has d (fun u v => G u v ∧ ¬ along m R u v))
    (hR : ∀ u v, along m R u v → G u v) :
    FullCovered d (Fintype.card F - 1) R := by
  let e : HoleIndex P × I ↪ F × Unit := ⟨_,markedPoint_injective D s m x y hx hy⟩
  refine ⟨F × Unit,HoleIndex P,inferInstance,inferInstance,e,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_unit,mul_one,Nat.sub_add_cancel Fintype.card_pos]
  · rw [← P.size_eq]
    simp only [HoleIndex,Color,Index,Shift,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    ring
  apply (D.remove hG hA hR (select s y)).mono_eq
  intro u v
  rw [holes_iff (R := R) (fun a => D.place (select (P := P) s y a)) m e (fun _ _ => rfl) u v]
  exact and_congr (not_congr ⟨fun h => Prod.ext h (Subsingleton.elim _ _),
    fun h => congrArg _ h⟩) Iff.rfl

end Palette.Grid

variable {I : Type} [Fintype I] [Nonempty I] {R : I → I → Prop}

/-- For any given modulus, the prescribed missing graph can cover all
but one point by disjoint copies, in a size one above a multiple. -/
theorem field_full (d : ℕ) (hd : 3 ≤ d) (A : Absorber d R) (M : ℕ) (hM : 0 < M) :
    ∃ g : ℕ, 0 < g ∧ M ∣ g ∧ FullCovered d g R := by
  obtain ⟨V,fin,m,G,⟨u,v,huv⟩,hG,hA,hR⟩ := nonempty_template hd A
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  haveI : Nonempty (Edge G) := by
    obtain ⟨_,_,he⟩ := hG
    obtain ⟨e,_⟩ := Edge.orient (fun x y h => ((he x y).mpr h).1)
      (fun x y h => (he y x).mp ((he x y).mpr h).symm) huv
    exact ⟨e⟩
  obtain ⟨F,field,ff,P,hq,hm⟩ := available (Grid.Color I G) M hM
    (bound (Grid.Domain G) (Grid.Color I G) + 1)
  let s := Classical.arbitrary I
  obtain ⟨D,x,y,hx,hy⟩ := Grid.starter m G P s hG (by omega)
  exact ⟨Fintype.card F - 1,by omega,hm,Grid.full D s m x y hx hy hG hA hR⟩

end TorsionRealization.Design
