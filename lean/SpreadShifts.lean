import SpreadLocal
import BlocksExplicit
import Mathlib.Tactic.FinCases

/-!
# Shifted parallel classes in a core star

The nonzero labels are partitioned into ordered zero-sum triples with
the last slot allowed to be zero. The latter triples are the opposite
pairs. Only the positions of nonzero labels have to be unique.
-/
namespace TorsionRealization.Core
open Finset
open scoped Classical
noncomputable section

structure Pack (A I : Type) [AddCommGroup A] where
  val : I → Fin 3 → A
  first : ∀ i, val i 0 ≠ 0
  second : ∀ i, val i 1 ≠ 0
  third : ∀ i, val i 2 = -(val i 0 + val i 1)
  cover : ∀ a : A, a ≠ 0 → ∃! z : I × Fin 3, val z.1 z.2 = a

namespace Pack
variable {I A X : Type} [AddCommGroup A] [AddCommGroup X] (p : Pack A I)
  (s : Rule A X) (tail : X → X)

def shift (tail : X → X) (d : X) (j : Fin 3) : X :=
  if j = 0 then 0 else if j = 1 then d else tail d

def block (d : X) (z : I × X) :=
  trio s (p.val z.1 0,z.2) (p.val z.1 1,z.2+d)

lemma crosses {d : X} (hd : d ≠ 0) (z : I × X) :
    Cross (p.val z.1 0,z.2) (p.val z.1 1,z.2+d) :=
  ⟨by simp [hd], Or.inl (p.first _)⟩

variable (law : ∀ i x d, s.op (p.val i 0) (p.val i 1) x (x+d) = x + tail d)

include law in
lemma places (d : X) (z : I × X) (a : A) (y : X) :
    (a,y) ∈ p.block s d z ↔ ∃ j, p.val z.1 j = a ∧ z.2 + shift tail d j = y := by
  rcases z with ⟨i,x⟩
  simp only [block,trio,mem_insert,mem_singleton,Prod.mk.injEq,Core.third,law]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨0,rfl,by simp [shift]⟩
    · exact ⟨1,rfl,rfl⟩
    · exact ⟨2,p.third _,rfl⟩
  · rintro ⟨j,e,h⟩
    fin_cases j
    · exact Or.inl ⟨e.symm,by simpa [shift] using h.symm⟩
    · exact Or.inr (Or.inl ⟨e.symm,h.symm⟩)
    · exact Or.inr (Or.inr ⟨e.symm.trans (p.third _),h.symm⟩)

lemma unique {i k : I} {j l : Fin 3} {a : A} (ha : a ≠ 0)
    (e : p.val i j = a) (f : p.val k l = a) : i = k ∧ j = l :=
  Prod.mk.inj ((p.cover a ha).unique (y₁ := (i,j)) (y₂ := (k,l)) e f)

include law in
lemma parallel (d : X) (v : A × X) (hv : v.1 ≠ 0) :
    ∃! z, v ∈ p.block s d z := by
  obtain ⟨⟨i,j⟩,e,_⟩ := p.cover _ hv
  refine ⟨(i,v.2-shift tail d j),(p.places s tail law _ _ _ _).mpr
    ⟨j,e,sub_add_cancel _ _⟩,?_⟩
  rintro ⟨k,x⟩ he
  obtain ⟨l,h,t⟩ := (p.places s tail law _ _ v.1 v.2).mp he
  obtain ⟨a,b⟩ := p.unique hv (i := k) (k := i) (l := j) h e
  exact Prod.ext a (eq_sub_iff_add_eq.mpr (by rw [← b]; exact t))

include law in
lemma distinct (d e : X) (z w : I × X) (h : p.block s d z = p.block s e w) :
    d = e ∧ z = w := by
  have test (j : Fin 3) (hj : p.val z.1 j ≠ 0) :
      w.1 = z.1 ∧ w.2 + shift tail e j = z.2 + shift tail d j := by
    have hv : (p.val z.1 j,z.2 + shift tail d j) ∈ p.block s e w := by
      rw [← h]
      exact (p.places s tail law _ _ _ _).mpr ⟨j,rfl,rfl⟩
    obtain ⟨k,hk,eq⟩ := (p.places s tail law _ _ _ _).mp hv
    obtain ⟨hi,rfl⟩ := p.unique hj hk rfl
    exact ⟨hi,eq⟩
  obtain ⟨a,b⟩ := test 0 (p.first _)
  have c := (test 1 (p.second _)).2
  simp [shift] at b c
  exact ⟨(add_left_cancel (b ▸ c : z.2 + e = z.2 + d)).symm,(Prod.ext a b).symm⟩

variable [Fintype A] [Fintype X]

def spread (law : ∀ i x d, s.op (p.val i 0) (p.val i 1) x (x+d) = x + tail d)
    (O : Finset X) (ho : 0 ∉ O) : Spread s O (I × X) where
  row := p.block s
  inside _d hd z := trio_in _ (p.crosses (fun k => ho (k ▸ hd)) z)
  live _d hd z := (p.crosses (fun k => ho (k ▸ hd)) z).trio_ne_zeroes _
  unique d _ := p.parallel s tail law d
  separate d _ e _ z w := p.distinct s tail law d e z w

omit [Fintype A] in
lemma affine_shift (j : ℕ) (x d : Ternary j) : (affine j).op x (x+d) = x + -d := by
  have h : -(x+x) = x := (affine j).idem x
  change -(x+(x+d)) = _
  rw [← add_assoc,neg_add,h]

def affineSpread {j : ℕ} (O : Finset (Ternary j)) (ho : 0 ∉ O) :
    Spread (A := A) (affine j).rule O (I × Ternary j) :=
  p.spread _ Neg.neg (fun _ => affine_shift j) O ho

end Pack
end
end TorsionRealization.Core
