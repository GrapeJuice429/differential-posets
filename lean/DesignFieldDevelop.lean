import DesignFieldCore
import DesignTools
import Mathlib.Tactic.Abel

/-!
# Developing a difference family

Starter edges are distinguished up to orientation by their field color
and their auxiliary difference. A single representative of each pair
of opposite scales resolves the orientation. A translation then sends
the two endpoints to the requested positions.
-/

noncomputable section
namespace TorsionRealization.Design.Palette
open Finset
open scoped Classical
variable {F C B S V : Type} [Field F] [Fintype F] [Fintype C]
  [AddCommGroup B] {P : Palette F C} {R : V → V → Prop}

structure Starter (P : Palette F C) (B : Type) [AddCommGroup B] (S : Type)
    (R : V → V → Prop) where
  label : S → V ↪ F
  aux : S → V → B
  sep : ∀ u v, R u v → u ≠ v
  symm : ∀ u v, R u v → R v u
  flip : ∀ a b : B, a-b = b-a
  cover : ∀ (c : C) (r : B), ∃ (s : S) (u v : V), R u v ∧
    P.color (label s u - label s v) = c ∧ aux s u - aux s v = r
  unique : ∀ (s t : S) (u v w z : V), R u v → R w z →
    P.color (label s u - label s v) = P.color (label t w - label t z) →
    aux s u - aux s v = aux t w - aux t z →
    s = t ∧ ((u = w ∧ v = z) ∨ (u = z ∧ v = w))

abbrev Source (P : Palette F C) (S B : Type) := S × ↥P.scales × F × B

namespace Starter
variable (D : Starter P B S R)

def place (p : P.Source S B) : V ↪ F × B where
  toFun u := (p.2.1.val * D.label p.1 u + p.2.2.1,D.aux p.1 u + p.2.2.2)
  inj' := by
    intro u v h
    exact (D.label _).injective (mul_left_cancel₀ (P.scale_ne_zero p.2.1.property)
      (add_right_cancel (congrArg Prod.fst h)))

theorem displacement (p : P.Source S B) (u v : V) :
    (D.place p u).1 - (D.place p v).1 =
      p.2.1.val * (D.label p.1 u - D.label p.1 v) := by
  simp [place,mul_sub]

theorem auxiliary (p : P.Source S B) (u v : V) :
    (D.place p u).2 - (D.place p v).2 = D.aux p.1 u - D.aux p.1 v := by
  simp [place]

theorem retains_color (p : P.Source S B) (u v : V) :
    P.color ((D.place p u).1 - (D.place p v).1) =
      P.color (D.label p.1 u - D.label p.1 v) := by
  rw [D.displacement,P.same_scale (P.mem_scales.mp p.2.1.property).1]

theorem source_unique (p q : P.Source S B) (x y : F × B)
    (h : along (D.place p) R x y) (k : along (D.place q) R x y) : p = q := by
  rcases p with ⟨s,a,z,e⟩
  rcases q with ⟨t,b,w,f⟩
  obtain ⟨i,j,rfl,rfl,hij⟩ := h
  obtain ⟨u,v,hu,hv,huv⟩ := k
  have hc := D.retains_color (t,b,w,f) u v
  rw [hu,hv,D.retains_color] at hc
  have he := D.auxiliary (t,b,w,f) u v
  rw [hu,hv,D.auxiliary] at he
  have hd := D.displacement (t,b,w,f) u v
  rw [hu,hv,D.displacement] at hd
  obtain ⟨rfl,ho⟩ := D.unique s t i j u v hij huv hc he
  have hne : D.label s i - D.label s j ≠ 0 :=
    sub_ne_zero.mpr (fun he => D.sep _ _ hij ((D.label _).injective he))
  change a.val * (D.label s i - D.label s j) = b.val * (D.label s u - D.label s v) at hd
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hab : a = b := Subtype.ext (mul_right_cancel₀ hne hd)
    subst b
    have hz : w = z := add_left_cancel (congrArg Prod.fst hu)
    have hf : f = e := add_left_cancel (congrArg Prod.snd hu)
    rw [hz,hf]
  rw [← neg_sub (D.label s i) (D.label s j),mul_neg,← neg_mul] at hd
  exact (P.not_opposite a.property b.property (mul_right_cancel₀ hne hd)).elim

theorem covered (x y : F × B) :
    (∃ p : P.Source S B, along (D.place p) R x y) ↔ x.1 ≠ y.1 := by
  constructor
  · rintro ⟨p,u,v,rfl,rfl,h⟩
    apply sub_ne_zero.mp
    rw [D.displacement]
    exact mul_ne_zero (P.scale_ne_zero p.2.1.property)
      (sub_ne_zero.mpr fun he => D.sep _ _ h ((D.label _).injective he))
  intro hxy
  obtain ⟨s,u,v,huv,hc,hr⟩ := D.cover (P.color (x.1-y.1)) (x.2-y.2)
  have hne : D.label s u - D.label s v ≠ 0 :=
    sub_ne_zero.mpr fun he => D.sep _ _ huv ((D.label _).injective he)
  obtain ⟨a,ha,he⟩ := (P.same_iff (sub_ne_zero.mpr hxy) hne).mp hc.symm
  have claim (i j : V) (h : R i j)
      (hd : x.1-y.1 = a*(D.label s i-D.label s j))
      (hb : D.aux s i-D.aux s j = x.2-y.2) :
      ∃ p : P.Source S B, along (D.place p) R x y := by
    refine ⟨(s,⟨a,ha⟩,y.1-a*D.label s j,y.2-D.aux s j),i,j,?_,?_,h⟩
    · rw [mul_sub] at hd
      apply Prod.ext
      · change a*D.label s i + (y.1-a*D.label s j) = x.1
        rw [← add_sub_assoc,add_comm,add_sub_assoc,← hd,add_sub_cancel]
      · change D.aux s i + (y.2-D.aux s j) = x.2
        rw [← add_sub_assoc,add_comm,add_sub_assoc,hb,add_sub_cancel]
    apply Prod.ext <;> simp [place]
  rcases he with he|he
  · exact claim u v huv he hr
  exact claim v u (D.symm u v huv) (by rw [he,← neg_sub,mul_neg,neg_neg]) ((D.flip _ _).trans hr)

variable [Fintype S] [Fintype B] {d : ℕ}

include D in
theorem full (h : Has d R) : Has d (fun x y : F × B => x.1 ≠ y.1) :=
  (Has.collect (fun p => h.embed (D.place p)) D.source_unique).mono_eq D.covered

/-- Replace the starter by an edge-deleted decomposition at selected
translation parameters. Uniqueness of the source makes the deletions
compatible over the entire developed graph. -/
theorem remove {J : Type} {T : V → V → Prop} (h : Has d R)
    (h' : Has d (fun x y => R x y ∧ ¬ T x y)) (hT : ∀ x y, T x y → R x y)
    (pick : J → P.Source S B) :
    Has d (fun x y : F × B => x.1 ≠ y.1 ∧ ¬ ∃ j, along (D.place (pick j)) T x y) := by
  let U (p : P.Source S B) (u v : V) := R u v ∧ ¬ ((∃ j, pick j = p) ∧ T u v)
  have hu (p : P.Source S B) : Has d (U p) := by
    by_cases he : ∃ j, pick j = p
    · exact h'.mono_eq fun x y => by
        exact ⟨fun h => ⟨h.1,fun a => h.2 a.2⟩,fun h => ⟨h.1,fun a => h.2 ⟨he,a⟩⟩⟩
    exact h.mono_eq fun x y =>
      ⟨fun h => ⟨h,fun a => he a.1⟩,fun h => h.1⟩
  have sub (p : P.Source S B) (x y : F × B)
      (h : along (D.place p) (U p) x y) : along (D.place p) R x y := by
    obtain ⟨u,v,rfl,rfl,h⟩ := h
    exact ⟨u,v,rfl,rfl,h.1⟩
  have dis (p q : P.Source S B) (x y : F × B)
      (h : along (D.place p) (U p) x y) (k : along (D.place q) (U q) x y) : p = q :=
    D.source_unique p q x y (sub _ _ _ h) (sub _ _ _ k)
  apply (Has.collect (fun p => (hu p).embed (D.place p)) dis).mono_eq
  intro x y
  constructor
  · rintro ⟨p,u,v,rfl,rfl,huv,hno⟩
    have hp : along (D.place p) R (D.place p u) (D.place p v) := ⟨u,v,rfl,rfl,huv⟩
    refine ⟨(D.covered _ _).mp ⟨p,hp⟩,?_⟩
    rintro ⟨j,w,z,hw,hz,ht⟩
    have he := D.source_unique (pick j) p _ _ ⟨w,z,hw,hz,hT _ _ ht⟩ hp
    rw [he] at hw hz
    rw [← (D.place p).injective hw,← (D.place p).injective hz] at hno
    exact hno ⟨⟨j,he⟩,ht⟩
  rintro ⟨hne,hno⟩
  obtain ⟨p,u,v,rfl,rfl,huv⟩ := (D.covered _ _).mpr hne
  refine ⟨p,u,v,rfl,rfl,huv,?_⟩
  rintro ⟨⟨j,he⟩,ht⟩
  exact hno ⟨j,u,v,by rw [he],by rw [he],ht⟩

end Starter
end TorsionRealization.Design.Palette
