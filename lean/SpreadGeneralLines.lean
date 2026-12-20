import MarkedDesign
import Mathlib.Tactic.FinCases

/-!
# Opposite pairs and the lines of the binary square

Write A[2] as X × X for a binary vector space X. Multiplication by
a primitive element of 𝔽₄ in these coordinates is (x,y) ↦ (y,x+y).
Its three-element orbits on nonzero vectors sum to zero. We choose
one ordering on each orbit, and likewise on each pair off A[2].
-/

namespace TorsionRealization.Core.Lines
open Direct
open scoped Classical
noncomputable section

/-- Index an orbit by its set of elements. Choosing one starting point
then orders each orbit without requiring an order on the ambient type. -/
private theorem partition {B : Type} [Fintype B] {n : ℕ} (v : B → Fin n → B)
    (self : ∀ b, b ∈ Set.range (v b)) (inj : ∀ b, Function.Injective (v b))
    (stable : ∀ b j, Set.range (v (v b j)) = Set.range (v b)) :
    ∃ (I : Type) (_ : Fintype I) (p : I × Fin n ≃ B), ∀ i, ∃ b, ∀ j, p (i,j) = v b j := by
  let orbit (b : B) := Set.range (v b)
  let I := ↥(Set.range orbit)
  let rep (i : I) := i.property.choose
  have hr (i : I) : orbit (rep i) = i.val := i.property.choose_spec
  let f (z : I × Fin n) := v (rep z.1) z.2
  have h (i : I) (j : Fin n) : orbit (f (i,j)) = i.val :=
    (stable (rep i) j).trans (hr i)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ he
      have hik : i = k := Subtype.ext ((h i j).symm.trans ((congrArg orbit he).trans (h k l)))
      subst k
      exact Prod.ext rfl (inj (rep i) he)
    intro b
    let i : I := ⟨orbit b,b,rfl⟩
    have hb : b ∈ orbit (rep i) := by rw [hr]; exact self b
    obtain ⟨j,hj⟩ := hb
    exact ⟨(i,j),hj⟩
  exact ⟨I,inferInstance,Equiv.ofBijective f hf,fun i => ⟨rep i,fun _ => rfl⟩⟩

abbrev Ordinary (A : Type) [AddCommGroup A] := {a : A // a ∉ Two A}
abbrev Involution (A : Type) [AddCommGroup A] := {a : Two A // a ≠ 0}
abbrev Binary (k : ℕ) := Fin k → ZMod 2

variable {A : Type} [AddCommGroup A] {k : ℕ}

def opposite (a : Ordinary A) : Ordinary A :=
  ⟨-a.val,fun h => a.property (by simpa using (Two A).neg_mem h)⟩

lemma opposite_ne (a : Ordinary A) : opposite a ≠ a := by
  intro he
  apply a.property
  apply AddSubgroup.torsionBy.nsmul_iff.mpr
  change (2:ℕ) • a.val = 0
  rw [two_nsmul]
  exact eq_neg_iff_add_eq_zero.mp (congrArg Subtype.val he.symm)

theorem pairs (A : Type) [AddCommGroup A] [Fintype A] :
    ∃ (I : Type) (_ : Fintype I) (p : I × Fin 2 ≃ Ordinary A),
      ∀ i, (p (i,1)).val = -(p (i,0)).val := by
  let v (a : Ordinary A) := ![a,opposite a]
  have inj (a) : Function.Injective (v a) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun h => (opposite_ne a h.symm).elim
    · exact fun h => (opposite_ne a h).elim
    exact fun _ => rfl
  have stable (a) (j) : Set.range (v (v a j)) = Set.range (v a) := by
    fin_cases j
    · rfl
    have h : opposite (opposite a) = a := Subtype.ext (neg_neg _)
    ext b
    simp [v,h,or_comm]
  obtain ⟨I,fi,p,hp⟩ := partition v (fun _ => ⟨0,rfl⟩) inj stable
  refine ⟨I,fi,p,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hp i
  rw [ha,ha]
  rfl

lemma self_neg (a : Two A) : a = -a := by
  apply Subtype.ext
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← two_nsmul]
  exact AddSubgroup.torsionBy.nsmul_iff.mp a.property

variable (f : Two A ≃+ Binary k × Binary k)

def rotate (a : Two A) : Two A := f.symm ((f a).2,(f a).1 + (f a).2)

lemma square (a : Two A) : rotate f (rotate f a) = -(a + rotate f a) := by
  rw [← self_neg]
  apply f.injective
  simp only [rotate,AddEquiv.apply_symm_apply,map_add]
  rfl

lemma cube (a : Two A) : rotate f (rotate f (rotate f a)) = a := by
  rw [square f (rotate f a),square f a]
  abel

lemma free (a : Two A) (h : rotate f a = a) : a = 0 := by
  have he := square f a
  rw [h,h,eq_neg_iff_add_eq_zero.mp (self_neg a),neg_zero] at he
  exact he

def step (a : Involution A) : Involution A :=
  ⟨rotate f a.val,fun he => a.property (by
    have hz : rotate f 0 = 0 := by simp [rotate]
    rw [← cube f a.val,he,hz,hz])⟩

lemma step_cube (a : Involution A) : step f (step f (step f a)) = a := Subtype.ext (cube f _)

lemma step_ne (a : Involution A) : step f a ≠ a :=
  fun h => a.property (free f _ (congrArg Subtype.val h))

lemma step_twice_ne (a : Involution A) : step f (step f a) ≠ a := by
  intro h
  have he := step_cube f a
  rw [h] at he
  exact step_ne f a he

/-- The ordered triples partition precisely the nonzero two-torsion.
The empty partition is allowed when k = 0. -/
theorem triples [Fintype A] (e : Two A ≃+ (Fin (2*k) → ZMod 2)) :
    ∃ (J : Type) (_ : Fintype J) (q : J × Fin 3 ≃ Involution A),
      ∀ i, (q (i,2)).val = -((q (i,0)).val + (q (i,1)).val) := by
  let g := e.trans (splitPower (ZMod 2) (two_mul k))
  let v (a : Involution A) := ![a,step g a,step g (step g a)]
  have inj (a) : Function.Injective (v a) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun h => (step_ne g a h.symm).elim
    · exact fun h => (step_twice_ne g a h.symm).elim
    · exact fun h => (step_ne g a h).elim
    · exact fun _ => rfl
    · exact fun h => (step_ne g (step g a) h.symm).elim
    · exact fun h => (step_twice_ne g a h).elim
    · exact fun h => (step_ne g (step g a) h).elim
    exact fun _ => rfl
  have mem (a b) : b ∈ Set.range (v a) ↔ b = a ∨ b = step g a ∨ b = step g (step g a) := by
    rw [Set.mem_range,Fin.exists_fin_succ,Fin.exists_fin_two]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  have next (a) : Set.range (v (step g a)) = Set.range (v a) := by
    ext b
    rw [mem,mem,step_cube,← or_assoc,or_comm]
  have stable (a) (j) : Set.range (v (v a j)) = Set.range (v a) := by
    fin_cases j
    · rfl
    · exact next a
    exact (next (step g a)).trans (next a)
  obtain ⟨J,fj,q,hq⟩ := partition v (fun _ => ⟨0,rfl⟩) inj stable
  refine ⟨J,fj,q,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hq i
  rw [ha,ha,ha]
  exact square g a.val

end
end TorsionRealization.Core.Lines
