import ExampleTernaryTable

/-!
# The triangle blocks

A missing contact at p forces the triangle through its two edges. The
table is closed under rerooting, so the same triangle accounts for the
missing contacts at the other two points. Taking the actual edge sets
as indices counts each triangle exactly once.
-/
namespace TorsionRealization.TwelveTernary
open Finset Graph
open scoped Classical
noncomputable section

def flag (p q r : Point) := r-p ∈ gaps (q-p)
def tri (p q r : Point) : Finset Vertex := {edge p q,edge p r,edge q r}
def validTriangle (T : Finset Vertex) := ∃ p q r, flag p q r ∧ T = tri p q r
abbrev Triangle := {T : Finset Vertex // validTriangle T}

variable {p q r s : Point}

lemma edge_eq : edge p q = edge r s ↔ p = r ∧ q = s ∨ p = s ∧ q = r := by
  simp only [edge,Sum.inl.injEq,Sym2.eq_iff]

lemma tri_swap (p q r : Point) : tri p q r = tri p r q := by
  ext i
  simp only [tri,mem_insert,mem_singleton,swap q r]
  tauto

lemma tri_turn (p q r : Point) : tri p q r = tri q p r := by
  ext i
  simp only [tri,mem_insert,mem_singleton,swap q p]
  tauto

namespace flag
variable (h : flag p q r)
include h

lemma first : p ≠ q := Ne.symm (sub_ne_zero.mp (gap_properties _ _ h).1)
lemma second : p ≠ r := Ne.symm (sub_ne_zero.mp (gap_properties _ _ h).2.1)
lemma third : q ≠ r := by
  intro e
  exact (gap_properties _ _ h).2.2.1 (congrArg (· - p) e)

lemma swap : flag p r q := (gap_properties _ _ h).2.2.2.1

lemma turn : flag q p r := by
  have k := (gap_properties _ _ h).2.2.2.2
  rwa [sub_sub_sub_cancel_right,neg_sub] at k

lemma card : (tri p q r).card = 3 := by
  have e : edge p q ≠ edge p r := fun k => h.third (edge_inj _ k)
  have f : edge p q ≠ edge q r := by
    rw [Graph.swap p q]
    exact fun k => h.second (edge_inj _ k)
  have g : edge p r ≠ edge q r := by
    rw [Graph.swap p r,Graph.swap q r]
    exact fun k => h.first (edge_inj _ k)
  simp [tri,e,f,g]

lemma other {s} (ne : s ≠ q) (hs : edge p s ∈ tri p q r) : s = r := by
  simp only [tri,mem_insert,mem_singleton] at hs
  rcases hs with e | e | e
  · exact (ne (edge_inj _ e)).elim
  · exact edge_inj _ e
  · exact ((edge_eq.mp e).elim (fun k => h.first k.1) (fun k => h.second k.1)).elim

end flag

lemma first_contact {T : Finset Vertex} {x y z}
    (h : flag x y z) (ht : T = tri x y z) (e : edge p q = edge x y) :
    ∃ r, flag p q r ∧ T = tri p q r := by
  rcases edge_eq.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,h,ht⟩
  exact ⟨_,h.turn,ht.trans (tri_turn _ _ _)⟩

lemma through (T : Triangle) (hi : edge p q ∈ T.val) :
    ∃ r, flag p q r ∧ T.val = tri p q r := by
  obtain ⟨x,y,z,h,ht⟩ := T.property
  rw [ht] at hi
  simp only [tri,mem_insert,mem_singleton] at hi
  rcases hi with e | e | e
  · exact first_contact h ht e
  · exact first_contact h.swap (ht.trans (tri_swap _ _ _)) e
  · exact first_contact h.turn.swap (ht.trans ((tri_turn _ _ _).trans (tri_swap _ _ _))) e

lemma no_tip (T : Triangle) (p) : tip p ∉ T.val := by
  obtain ⟨x,y,z,h,ht⟩ := T.property
  simp [ht,tri,tip,edge]

lemma no_loop (T : Triangle) (p) : edge p p ∉ T.val := by
  intro he
  obtain ⟨r,h,_⟩ := through T he
  exact h.first rfl

lemma two_edges (T : Triangle) (ne : q ≠ r) (hq : edge p q ∈ T.val)
    (hr : edge p r ∈ T.val) : flag p q r ∧ T.val = tri p q r := by
  obtain ⟨s,h,e⟩ := through T hq
  rw [e] at hr
  obtain rfl := h.other ne.symm hr
  exact ⟨h,e⟩

lemma two_count (ne : q ≠ r) :
    hits (fun T : Triangle => edge p q ∈ T.val ∧ edge p r ∈ T.val) =
      if flag p q r then 1 else 0 := by
  split
  · rename_i h
    rw [hits.eq_one]
    refine ⟨⟨tri p q r, p,q,r,h,rfl⟩,by simp [tri],?_⟩
    exact fun T k => Subtype.ext (two_edges T ne k.1 k.2).2
  · rename_i h
    exact hits.eq_zero.mpr fun T k => h (two_edges T ne k.1 k.2).1

lemma common_point (T : Triangle) {i j} (hi : i ∈ T.val) (hj : j ∈ T.val) :
    ∃ p, i ∈ fan p ∧ j ∈ fan p := by
  obtain ⟨x,y,z,h,ht⟩ := T.property
  simp only [ht,tri,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | (use x; simp; done) | (use y; simp; done) | (use z; simp)

lemma triangle_count (p q : Point) :
    hits (fun T : Triangle => edge p q ∈ T.val) = (gaps (q-p)).card := by
  let G := gaps (q-p)
  let U := {T : Triangle // edge p q ∈ T.val}
  have fl (a : G) : flag p q (p + a.val) := by
    rw [flag,add_sub_cancel_left]
    exact a.property
  let F : G → U := fun a => ⟨⟨tri p q (p + a.val),p,q,_,fl a,rfl⟩, by simp [tri]⟩
  have inj : Function.Injective F := by
    intro a b eq
    have e : tri p q (p+a.val) = tri p q (p+b.val) :=
      congrArg (fun v : U => v.val.val) eq
    have k : edge p (p+a.val) ∈ tri p q (p+b.val) := by rw [← e]; simp [tri]
    exact Subtype.ext (add_left_cancel ((fl b).other (fl a).third.symm k))
  have surj : Function.Surjective F := by
    intro T
    obtain ⟨r,h,e⟩ := through T.val T.property
    refine ⟨⟨r-p,h⟩,Subtype.ext (Subtype.ext ?_)⟩
    change tri p q (p+(r-p)) = T.val.val
    rw [add_sub_cancel,e]
  have card : Fintype.card U = G.card := by
    rw [← Fintype.card_congr (Equiv.ofBijective F ⟨inj,surj⟩),Fintype.card_coe]
  rw [hits.eq_card,← Fintype.card_subtype]
  exact card

end
end TorsionRealization.TwelveTernary
