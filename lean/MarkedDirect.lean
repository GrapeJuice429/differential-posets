import MarkedActual
import MarkedRealization
/- State the main theorem at the level of cover matrices.
   This uses the actual dot product, reduction mod 1, the integral vectors, a single
   labeling of the two adjacent maps, and a star switch between *any* two members. -/
namespace TorsionRealization.Direct
open TorsionRealization Matrix Function
open scoped Classical
noncomputable section

variable {r : ℕ} {P V : Type} [Fintype P] [Fintype V] {S : Stars r P V}
  {G I : Type} [AddCommGroup G]

def direct (p : ℕ → ℕ) (L : Layout S) (Y : Marked G) : Prop :=
  ∃ (X : Type) (_ : PartialOrder X) (o : Differential.Ordinary r p X)
    (a : P ≃ Fin (p 1)) (b : V ≃ Fin (p 2)) (c : L.Top ≃ Fin (p 3))
    (f : torsion (incidenceZ o 2 * (incidenceZ o 2)ᵀ) ≃+ G),
    (∀ i j, incidenceZ o 0 i j = 1) ∧
    (∀ i j, incidenceZ o 1 (b i) (a j) = S.D i j) ∧
    (∀ i j, incidenceZ o 2 (c i) (b j) = L.C i j) ∧
    (∀ n, p (n+4) = p (n+2) + r * p (n+3)) ∧
    Nonempty (torsion (incidenceZ o 2) ≃+ Y.H) ∧
    Nonempty (((Fin (p 2) → ℤ) ⧸ LinearMap.range (incidenceZ o 2)ᵀ.mulVecLin) ≃+ Y.H) ∧
    (∀ x y : R (incidenceZ o 2),
      Y.form (f (toG (incidenceZ o 2) (ordinary_prefix o).injective x))
             (f (toG (incidenceZ o 2) (ordinary_prefix o).injective y)) =
        qz (∑ i, x.val i * y.val i)) ∧
    (∀ x : R (incidenceZ o 2),
      f (toG (incidenceZ o 2) (ordinary_prefix o).injective x) ∈ Y.H ↔
        ∃ z : Fin (p 2) → ℤ, ∀ i, (z i : ℚ) = x.val i)

theorem actual {p : ℕ → ℕ} {L : Layout S} {Y : Marked G}
    (h : Carries p L Y) : direct p L Y := by
  obtain ⟨X,po,o,a,b,c,t,d,e,hn,u,⟨f⟩⟩ := h
  have hi := (ordinary_prefix o).injective
  refine ⟨X,po,o,a,b,c,f.toAddEquiv,t,d,e,hn,u,
    ⟨(markEquiv _ hi).trans f.markEquiv⟩,?_,?_⟩
  · intro x y
    exact (f.pairing _ _).trans (gramForm_toG _ hi x y)
  intro x
  refine (f.marked _).trans ((toG_mem_mark _ hi x).trans ?_)
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,fun _ => rfl⟩
  rintro ⟨z,hz⟩
  exact ⟨z,Subtype.ext (funext hz)⟩

theorem between {p : P} {L M N : Layout S} (m : OneStar p L M) (n : OneStar p L N) :
    OneStar p M N := by
  obtain ⟨u,su,eu⟩ := m.changed
  obtain ⟨v,sv,ev⟩ := n.changed
  refine ⟨fun q h => (n.same q h).trans (m.same q h).symm,⟨u.symm.trans v,?_,?_⟩,
    n.singleton.trans m.singleton.symm⟩
  · intro x hx
    have h := congrArg u.symm (su x hx)
    rw [Equiv.symm_apply_apply] at h
    rw [Equiv.trans_apply,← h,sv x hx]
  rw [eu,ev]
  simp [rename,Finset.image_image,Function.comp_def]

variable {A : I → Type} [∀ i, AddCommGroup (A i)]
theorem simultaneous_direct [Finite I] [∀ i, Finite (A i)] (Y : ∀ i, Marked (A i)) :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℕ, 0 < r → L ∣ r →
      ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
        (pin : P) (D : I → Layout S) (p : ℕ → ℕ),
        (∀ i j, OneStar pin (D i) (D j) ∧
          (D i).Cᵀ * (D i).C = (D j).Cᵀ * (D j).C) ∧
        ∀ i, direct p (D i) (Y i) := by
  obtain ⟨L,hL,ready⟩ := simultaneous_marked Y
  refine ⟨L,hL,?_⟩
  intro r hr dv
  obtain ⟨P,V,_,_,S,pin,B,_,each⟩ := ready r hr dv
  choose D hD using each
  exact ⟨P,V,inferInstance,inferInstance,S,pin,D,B.sizes,
    fun i j => ⟨between (hD i).1 (hD j).1,(D i).same_gram (D j)⟩,
    fun i => actual (hD i).2.2.2.2.2⟩

end
end TorsionRealization.Direct
