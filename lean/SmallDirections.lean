import SmallNeighbors
import SmallOpposite

/-!
# Projecting a vector label along a direction

For two coordinates, the determinant with a fixed nonzero vector gives
a functional with that kernel. Over the binary and ternary fields the
nonzero vectors in this kernel form respectively a singleton and a
sign class. The small field identities are checked by kernel reduction.
-/

namespace TorsionRealization.Small
noncomputable section
open Finset
open scoped Classical

abbrev Vec2 (p : ℕ) := ZMod p × ZMod p

def det {p : ℕ} (x : Vec2 p) : Vec2 p →+ ZMod p where
  toFun y := x.1 * y.2 - x.2 * y.1
  map_zero' := by simp
  map_add' y z := by simp; ring

def project {p : ℕ} {V : Type} (x : Vec2 p) (a : V → Vec2 p) : V → ZMod p :=
  fun e => det x (a e)

theorem det2_nonzero : ∀ x y : Vec2 2, x ≠ 0 →
    (det x y ≠ 0 ↔ y ≠ 0 ∧ y ≠ x) := by decide

theorem det3_nonzero : ∀ x y : Vec2 3, x ≠ 0 →
    (det x y ≠ 0 ↔ y ≠ 0 ∧ ¬(y = x ∨ y = -x)) := by decide

theorem det2_independent {V : Type} {a b : V → ZMod 2} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) {x : Vec2 2} (hx : x ≠ 0) :
    project x (fun e => (a e, b e)) ≠ 0 := by
  have h : ∀ x : Vec2 2, x ≠ 0 →
      (∀ y, det x y = 0 → y.1 = 0) ∨ (∀ y, det x y = 0 → y.2 = 0) ∨
      (∀ y, det x y = 0 → y.1 = y.2) := by decide
  intro hz
  have hh (e : V) : det x (a e, b e) = 0 := congrFun hz e
  rcases h x hx with ht | ht | ht
  · exact ha (funext fun e => ht _ (hh e))
  · exact hb (funext fun e => ht _ (hh e))
  · exact hab (funext fun e => ht _ (hh e))

theorem det3_independent {V : Type} {a b : V → ZMod 3} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : ¬(a = b ∨ a = -b)) {x : Vec2 3} (hx : x ≠ 0) :
    project x (fun e => (a e, b e)) ≠ 0 := by
  have h : ∀ x : Vec2 3, x ≠ 0 →
      (∀ y, det x y = 0 → y.1 = 0) ∨ (∀ y, det x y = 0 → y.2 = 0) ∨
      (∀ y, det x y = 0 → y.1 = y.2) ∨ (∀ y, det x y = 0 → y.1 = -y.2) := by decide
  intro hz
  have hh (e : V) : det x (a e, b e) = 0 := congrFun hz e
  rcases h x hx with ht | ht | ht | ht
  · exact ha (funext fun e => ht _ (hh e))
  · exact hb (funext fun e => ht _ (hh e))
  · exact hab (.inl (funext fun e => ht _ (hh e)))
  · exact hab (.inr (funext fun e => ht _ (hh e)))

namespace Diagram

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r p : ℕ}
  (D : Diagram r P V B)

theorem project_live (x : Vec2 p) (a : V → Vec2 p) (i : P) :
    D.live (project x a) i ⊆ D.live a i := D.map_live (det x) a i

theorem project_valence2 {x : Vec2 2} (hx : x ≠ 0) (a : V → Vec2 2) (i : P) :
    D.count a i x + D.valence (project x a) i = D.valence a i := by
  have h : D.live (project x a) i = (D.live a i).filter fun e => a e ≠ x := by
    ext e
    simp only [D.mem_live, project, det2_nonzero _ _ hx, mem_filter, and_assoc]
  have hc : D.count a i x = ((D.live a i).filter fun e => a e = x).card := by
    unfold count
    congr 1
    ext
    simp
  unfold valence
  rw [h, hc]
  exact card_filter_partition _ _

theorem project_valence3 {x : Vec2 3} (hx : x ≠ 0) (a : V → Vec2 3) (i : P) :
    D.mass a i x + D.valence (project x a) i = D.valence a i := by
  have h : D.live (project x a) i = D.apart a i x := by
    ext e
    simp only [D.mem_apart, D.mem_live, project, det3_nonzero _ _ hx, and_assoc]
  have hx' : x ≠ -x := (by decide : ∀ y : Vec2 3, y ≠ 0 → y ≠ -y) _ hx
  unfold valence
  rw [h]
  exact D.apart_card hx' a i

variable {D}

theorem Solution.projected {a : V → Vec2 p} (ha : D.Solution a) (x : Vec2 p) :
    D.Solution (project x a) := ha.map (det x)

theorem Solution.projection_small {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    {a : V → A} (ha : D.Solution a) (f : A →+ G) {i : P}
    (hs : D.valence (fun e => f (a e)) i < 5) :
    D.valence a i + D.valence (fun e => f (a e)) i ≤ r - 1 := by
  apply ha.nonpair_budget (D.map_live f a i)
  intro e he hk
  obtain ⟨hi, he'⟩ := D.mem_live.mp he
  exact (Nat.not_le_of_gt hs) ((ha.map f).endpoint he' (D.mem_line.mpr hi) hk)

end Diagram
end
end TorsionRealization.Small
