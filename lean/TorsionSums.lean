import TorsionDescent

/-!
# Orthogonal sums and hyperbolic forms

All constructions here retain the marked subgroup. The hyperbolic construction
provides a target with any prescribed finite abelian group as that subgroup.
-/

namespace TorsionRealization
noncomputable section
open Function

variable {G G' G'' : Type*} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G'']

namespace Isometry

variable {X : Marked G} {Y : Marked G'} {Z : Marked G''}

def symm (f : Isometry X Y) : Isometry Y X where
  toAddEquiv := f.toAddEquiv.symm
  pairing x y := by
    rw [← f.pairing, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  marked x := by
    rw [← f.marked, AddEquiv.apply_symm_apply]

def trans (f : Isometry X Y) (g : Isometry Y Z) : Isometry X Z where
  toAddEquiv := f.toAddEquiv.trans g.toAddEquiv
  pairing x y := by rw [AddEquiv.trans_apply, AddEquiv.trans_apply, g.pairing, f.pairing]
  marked x := by rw [AddEquiv.trans_apply, g.marked, f.marked]

def markEquiv (f : Isometry X Y) : X.H ≃+ Y.H where
  toFun x := ⟨f.toAddEquiv x, (f.marked x).2 x.2⟩
  invFun y := ⟨f.toAddEquiv.symm y, (f.symm.marked y).2 y.2⟩
  left_inv _ := Subtype.ext (f.toAddEquiv.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.toAddEquiv.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add f.toAddEquiv (x : G) (y : G))

end Isometry

namespace Marked

/-- Transport along an additive isomorphism. -/
def pull (X : Marked G) (e : G' ≃+ G) : Marked G' where
  form := pullForm X.form e.toAddMonoidHom
  symm x y := X.symm (e x) (e y)
  perfect := by
    constructor
    · intro x y h
      apply e.injective
      apply X.perfect.1
      ext z
      obtain ⟨w, rfl⟩ := e.surjective z
      exact DFunLike.congr_fun h w
    · intro χ
      obtain ⟨g, hg⟩ := X.perfect.2 (χ.comp e.symm.toAddMonoidHom)
      refine ⟨e.symm g, AddMonoidHom.ext fun y => ?_⟩
      change X.form (e (e.symm g)) (e y) = χ y
      simp [hg]
  H := X.H.comap e.toAddMonoidHom
  self_perp x := by
    change e x ∈ X.H ↔ _
    rw [X.self_perp]
    constructor
    · intro h y
      exact h ⟨e y, y.2⟩
    · intro h y
      have hm : e (e.symm y) ∈ X.H := by rw [e.apply_symm_apply]; exact y.2
      have hy := h ⟨e.symm y, hm⟩
      change X.form (e x) (e (e.symm y)) = 0 at hy
      rwa [e.apply_symm_apply] at hy

def pullIsometry (X : Marked G) (e : G' ≃+ G) : Isometry (X.pull e) X where
  toAddEquiv := e
  pairing _ _ := rfl
  marked _ := Iff.rfl

/-- A trivial group has its unique possible marked pairing. -/
def trivial (G : Type*) [AddCommGroup G] [Subsingleton G] : Marked G where
  form := 0
  symm _ _ := rfl
  perfect := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun χ => ⟨0, ?_⟩⟩
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  H := ⊤
  self_perp _ := iff_of_true (AddSubgroup.mem_top _) (fun _ => rfl)

section Product

variable [Finite G] [Finite G'] (X : Marked G) (Y : Marked G')

/-- The orthogonal sum of two marked groups. -/
def prod : Marked (G × G') where
  form := pullForm X.form (AddMonoidHom.fst _ _) + pullForm Y.form (AddMonoidHom.snd _ _)
  symm x y := congr_arg₂ (· + ·) (X.symm x.1 y.1) (Y.symm x.2 y.2)
  perfect := by
    apply perfect_of_injective
    rw [injective_iff_map_eq_zero]
    intro x h
    have h' (y : G × G') : X.form x.1 y.1 + Y.form x.2 y.2 = 0 :=
      DFunLike.congr_fun h y
    exact Prod.ext (X.detect_zero fun y => by simpa using h' (y, 0))
      (Y.detect_zero fun y => by simpa using h' (0, y))
  H := X.H.prod Y.H
  self_perp x := by
    rw [AddSubgroup.mem_prod]
    constructor
    · rintro ⟨hx, hy⟩ ⟨z, hz⟩
      exact (congr_arg₂ (· + ·) (X.isotropic ⟨_, hx⟩ ⟨_, hz.1⟩)
        (Y.isotropic ⟨_, hy⟩ ⟨_, hz.2⟩)).trans (zero_add _)
    · intro h
      have h' (y : X.H) (z : Y.H) : X.form x.1 y + Y.form x.2 z = 0 :=
        h ⟨(y, z), y.2, z.2⟩
      rw [X.self_perp, Y.self_perp]
      exact ⟨fun y => by simpa using h' y 0, fun z => by simpa using h' 0 z⟩

@[simp] theorem prod_form (x y : G × G') :
    (X.prod Y).form x y = X.form x.1 y.1 + Y.form x.2 y.2 := rfl

def prodMark : (X.prod Y).H ≃+ X.H × Y.H := X.H.prodEquiv Y.H

end Product

section Family

variable {I : Type*} [Fintype I] {A : I → Type*}
  [∀ i, AddCommGroup (A i)] (X : ∀ i, Marked (A i))

/-- Sum of the component pairings. -/
def sumForm : ((i : I) → A i) →+ ((i : I) → A i) →+ QZ where
  toFun x := {
    toFun y := ∑ i, (X i).form (x i) (y i)
    map_zero' := by simp
    map_add' y z := by simp [Finset.sum_add_distrib] }
  map_zero' := by ext y; simp
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    simp [Finset.sum_add_distrib]

@[simp] theorem sumForm_apply (x y : (i : I) → A i) :
    sumForm X x y = ∑ i, (X i).form (x i) (y i) := rfl

theorem sumForm_single [DecidableEq I] (x : (i : I) → A i) (i : I) (a : A i) :
    sumForm X x (Pi.single i a) = (X i).form (x i) a := by
  rw [sumForm_apply, Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

variable [∀ i, Finite (A i)]

/-- The orthogonal sum of a finite family, including the empty family. -/
def pi : Marked ((i : I) → A i) where
  form := sumForm X
  symm x y := Finset.sum_congr rfl fun i _ => (X i).symm (x i) (y i)
  perfect := by
    classical
    apply perfect_of_injective
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext i
    apply (X i).detect_zero
    intro a
    rw [← sumForm_single X x i a, hx, AddMonoidHom.zero_apply]
  H := AddSubgroup.pi Set.univ (fun i => (X i).H)
  self_perp x := by
    classical
    constructor
    · intro hx y
      exact Finset.sum_eq_zero fun i _ =>
        (X i).isotropic ⟨_, hx i (Set.mem_univ _)⟩ ⟨_, y.2 i (Set.mem_univ _)⟩
    · intro h i _
      apply ((X i).self_perp _).2
      intro a
      have ha : Pi.single i (a : A i) ∈ AddSubgroup.pi Set.univ (fun j => (X j).H) := by
        intro j _
        by_cases hij : j = i
        · subst j
          rw [Pi.single_eq_same]
          exact a.2
        · rw [Pi.single_eq_of_ne hij]
          exact (X j).H.zero_mem
      rw [← sumForm_single X x i a]
      exact h ⟨_, ha⟩

/-- Coordinates of the marked subgroup of an orthogonal sum. -/
def piMark : (pi X).H ≃+ ((i : I) → (X i).H) where
  toFun x i := ⟨x.val i, x.2 i (Set.mem_univ _)⟩
  invFun y := ⟨fun i => (y i).val, fun i _ => (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end Family
end Marked

/-- The hyperbolic pairing on a group plus its dual. -/
def hyperbolicForm (G : Type*) [AddCommGroup G] :
    G × (G →+ QZ) →+ G × (G →+ QZ) →+ QZ where
  toFun x := {
    toFun y := x.2 y.1 + y.2 x.1
    map_zero' := by simp
    map_add' y z := by simp [add_add_add_comm] }
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp [add_add_add_comm]

@[simp] theorem hyperbolicForm_apply (x y : G × (G →+ QZ)) :
    hyperbolicForm G x y = x.2 y.1 + y.2 x.1 := rfl

/-- A finite group occurs as the marked subgroup of a hyperbolic target. -/
def hyperbolic (G : Type*) [AddCommGroup G] [Finite G] :
    Marked (G × (G →+ QZ)) where
  form := hyperbolicForm G
  symm _ _ := add_comm _ _
  perfect := by
    letI : Finite (G →+ QZ) := Finite.of_equiv _ (dual_equiv G).some.symm.toEquiv
    apply perfect_of_injective
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h (y : G × (G →+ QZ)) : x.2 y.1 + y.2 x.1 = 0 := DFunLike.congr_fun hx y
    exact Prod.ext (eq_zero_of_dual fun χ => by simpa using h (0, χ))
      (AddMonoidHom.ext fun y => by simpa using h (y, 0))
  H := (AddMonoidHom.snd G (G →+ QZ)).ker
  self_perp x := by
    change x.2 = 0 ↔ _
    constructor
    · intro hx y
      have hy : y.val.2 = 0 := y.2
      simp [hx, hy]
    · intro h
      ext t
      simpa using h ⟨(t, 0), rfl⟩

/-- The first factor is exactly the specified hyperbolic subgroup. -/
def hyperbolicMark (G : Type*) [AddCommGroup G] [Finite G] :
    (hyperbolic G).H ≃+ G where
  toFun x := x.val.1
  invFun x := ⟨(x, 0), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Eq.symm x.2))
  right_inv _ := rfl
  map_add' _ _ := rfl

end
end TorsionRealization
