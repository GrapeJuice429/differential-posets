import DesignTools
import Mathlib.Data.Fintype.Prod

/-!
# Edge-indexed simple graphs for the finite removal construction

An arbitrary orientation gives each edge two ports. The edge index
is retained when passing to an image which identifies vertices.
-/
namespace TorsionRealization.Design
open Finset
open scoped Classical
noncomputable section

variable {E I V W : Type}

abbrev Ports (E V : Type) := E → Bool → V

namespace Ports
variable (u : Ports E V)

/-- Incidence of a vertex with an edge. -/
def atEdge (e : E) (x : V) := ∃ i, u e i = x

def rel (x y : V) := x ≠ y ∧ ∃ e, u.atEdge e x ∧ u.atEdge e y

/-- Simplicity: distinct ends and at most one edge per pair of ends. -/
structure Simple : Prop where
  inj : ∀ e, Function.Injective (u e)
  unique : ∀ ⦃e f x y⦄, x ≠ y → u.atEdge e x → u.atEdge e y →
    u.atEdge f x → u.atEdge f y → e = f

def incident (x : V) := {e : E // u.atEdge e x}

instance [Fintype E] (x : V) : Fintype (u.incident x) :=
  inferInstanceAs (Fintype {e : E // u.atEdge e x})

def degree [Fintype E] (x : V) := Fintype.card (u.incident x)

def Divisible [Fintype E] (k : ℕ) := ∀ x, k ∣ u.degree x

def embed (e : V ↪ W) : Ports E W := fun i p => e (u i p)

lemma ends (i : E) (b : Bool) : u.atEdge i (u i b) := ⟨b,rfl⟩

lemma either (i : E) (x : V) : u.atEdge i x ↔ u i false = x ∨ u i true = x := by
  simp [atEdge,Bool.exists_bool]

lemma rel_symm {x y : V} (h : u.rel x y) : u.rel y x := by
  obtain ⟨hn,i,hx,hy⟩ := h
  exact ⟨hn.symm,i,hy,hx⟩

lemma embed_at (e : V ↪ W) (i : E) (x : V) :
    (u.embed e).atEdge i (e x) ↔ u.atEdge i x := by
  simp [atEdge, embed, e.injective.eq_iff]

lemma embed_rel (e : V ↪ W) : (u.embed e).rel = along e u.rel := by
  funext x y
  apply propext
  constructor
  · rintro ⟨ne,i,⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨u i a,u i b,rfl,rfl,fun h => ne (congrArg e h),i,u.ends i a,u.ends i b⟩
  · rintro ⟨x,y,rfl,rfl,ne,i,hx,hy⟩
    exact ⟨e.injective.ne ne,i,(u.embed_at _ _ _).mpr hx,(u.embed_at _ _ _).mpr hy⟩

lemma degree_eq [Fintype E] (x : V) :
    u.degree x = (univ.filter fun e => u.atEdge e x).card := by
  unfold degree incident
  rw [Fintype.card_subtype]

lemma Simple.embed {u : Ports E V} (h : u.Simple) (e : V ↪ W) : (u.embed e).Simple := by
  refine ⟨fun i => e.injective.comp (h.inj i),?_⟩
  rintro i j _ _ hn ⟨a,rfl⟩ ⟨b,rfl⟩ x y
  exact h.unique (fun eq => hn (congrArg e eq)) (u.ends i a) (u.ends i b)
    ((u.embed_at _ _ _).mp x) ((u.embed_at _ _ _).mp y)

lemma Divisible.embed [Fintype E] {k : ℕ} {u : Ports E V} (h : u.Divisible k)
    (e : V ↪ W) : (u.embed e).Divisible k := by
  intro w
  by_cases hw : ∃ x, e x = w
  · obtain ⟨x,rfl⟩ := hw
    simpa only [degree_eq, embed_at] using h x
  · rw [degree_eq,filter_eq_empty_iff.mpr (by
      rintro i _ ⟨a,ea⟩
      exact hw ⟨_,ea⟩),card_empty]
    exact dvd_zero _

end Ports

/-- Ordered representatives for the edges of a complete graph. -/
abbrev Pair (I : Type) [LinearOrder I] := {p : I × I // p.1 < p.2}

namespace Pair
variable [LinearOrder I]

def ends (I : Type) [LinearOrder I] : Ports (Pair I) I :=
  fun p b => if b then p.val.2 else p.val.1

@[simp] lemma touches (p : Pair I) (i : I) :
    (ends I).atEdge p i ↔ p.val.1 = i ∨ p.val.2 = i := by
  rw [Ports.either]
  simp [ends]

lemma simple (I : Type) [LinearOrder I] : (ends I).Simple := by
  constructor
  · intro p i j
    have e := p.2.ne
    cases i <;> cases j <;> simp [ends,e,e.symm]
  · intro p q x y ne px py qx qy
    simp only [touches] at px py qx qy
    have orient (i : Pair I) (h : i.val.1 = x ∨ i.val.2 = x)
        (k : i.val.1 = y ∨ i.val.2 = y) :
        i.val = if x < y then (x,y) else (y,x) := by
      rcases h with hx|hx <;> rcases k with hy|hy
      · exact (ne (hx.symm.trans hy)).elim
      · have e : x < y := by rw [← hx,← hy]; exact i.2
        rw [if_pos e,← hx,← hy]
      · have e : y < x := by rw [← hx,← hy]; exact i.2
        rw [if_neg e.not_gt,← hx,← hy]
      · exact (ne (hx.symm.trans hy)).elim
    exact Subtype.ext ((orient p px py).trans (orient q qx qy).symm)

lemma cover {x y : I} (ne : x ≠ y) : ∃ e, (ends I).atEdge e x ∧ (ends I).atEdge e y := by
  rcases ne.lt_or_gt with h|h
  · exact ⟨⟨(x,y),h⟩,by simp⟩
  · exact ⟨⟨(y,x),h⟩,by simp⟩

theorem complete (x y : I) : (ends I).rel x y ↔ x ≠ y :=
  ⟨And.left,fun h => ⟨h,cover h⟩⟩

end Pair
end
end TorsionRealization.Design
