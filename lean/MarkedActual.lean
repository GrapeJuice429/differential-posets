import BlocksSimultaneous
import TorsionTransfer
/- Test the unpaired parameter bounds using only the actual cover matrices and genuine
   integral quotients. In particular no matrix injectivity is added as an assumption. -/
namespace TorsionRealization.Direct
open TorsionRealization Matrix Function
open scoped Classical
noncomputable section

variable {r : ℕ} {p : ℕ → ℕ} {X : Type} [PartialOrder X]

def incidenceZ (o : Differential.Ordinary r p X) (n : ℕ) :
    Matrix (Fin (p (n+1))) (Fin (p n)) ℤ :=
  Matrix.of fun i j => if o.level n j ⋖ o.level (n+1) i then 1 else 0

abbrev torsion {V B : Type} [Fintype V] (C : Matrix B V ℤ) :=
  ↥(AddCommGroup.torsion ((B → ℤ) ⧸ LinearMap.range C.mulVecLin))

def attains (r : ℕ) (A : Type) [AddCommGroup A] : Prop :=
  ∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Differential.Ordinary r p X),
    0 < r ∧ Nonempty (torsion (incidenceZ o 2) ≃+ A) ∧
    Nonempty (((Fin (p 2) → ℤ) ⧸ LinearMap.range (incidenceZ o 2)ᵀ.mulVecLin) ≃+ A)

theorem bridge {A : Type} [AddCommGroup A] (h : Realized r A) : attains r A := by
  obtain ⟨P,V,B,_,_,_,D,C,⟨p,X,po,o,a,b,c,_,maps,_⟩,_,⟨u⟩⟩ := h
  have row := upZ_labels o (n := 2) c b maps
  have inj := (ordinary_prefix o).injective
  have hi : Injective C.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let w := fun i => z (b.symm i)
    have eq : (upZ o 2).mulVecLin w = 0 := by
      funext i
      obtain ⟨i,rfl⟩ := c.surjective i
      change (∑ j, upZ o 2 (c i) j * w j) = (0 : ℤ)
      rw [← Equiv.sum_comp b (fun j => upZ o 2 (c i) j * w j)]
      simp only [w,row,Equiv.symm_apply_apply]
      exact congrFun hz i
    have hw := inj (eq.trans (map_zero _).symm)
    funext j
    simpa [w] using congrFun hw (b j)
  let f := (Reindex.gram c b row hi inj).upEquiv.trans u
  exact ⟨p,X,po,o,o.positive,⟨f⟩,⟨(torCokTranspose _ inj).symm.trans f⟩⟩

theorem both_bounds (A : Type) [AddCommGroup A] [Finite A] [Nontrivial A] :
    (∃ r, attains r A ∧ r < 12 * (Nat.card A)^2) ∧
    (∃ r, attains r A ∧ r ≤ 4 * (Nat.card A)^2) := by
  obtain ⟨r,hr,bs⟩ := explicit_torsion A
  obtain ⟨s,hs,bt⟩ := quadratic_torsion A
  exact ⟨⟨r,bridge hr,bs⟩,⟨s,bridge hs,bt⟩⟩

theorem concrete_even : attains 16 (ZMod 2) := by
  have he : Even (Fintype.card (ZMod 2)) := by rw [ZMod.card]; decide
  have hh : Fintype.card (ZMod 2 × ZMod 2) = 4 := by rw [Fintype.card_prod,ZMod.card]
  have hh' := even_quotient (A := ZMod 2 × ZMod 2) (H := ZMod 2)
    (by omega) (product_total he he) (AddMonoidHom.snd _ _) (fun x => ⟨(0,x),rfl⟩)
    (by rw [hh]; decide)
  rw [hh] at hh'
  exact bridge hh'

theorem concrete_odd : attains 18 (ZMod 3) := by
  have hh : Fintype.card (ZMod 3) = 3 := ZMod.card _
  have hh' := skolem_quotient (A := ZMod 3) (H := ZMod 3)
    (by omega) (odd_total (by rw [hh]; decide)) (AddMonoidHom.id _) Function.surjective_id
    1 (by omega)
  rw [hh] at hh'
  exact bridge hh'

end
end TorsionRealization.Direct
