import BinaryPlan
import SmallGroup

/-!
# The active indicator and the integral presentation

The binary indicator satisfies the block relations including singletons.
Conversely every solution in an abelian group vanishes off the active
edges and is constant, of exponent at most two, on the active edges.
-/
namespace TorsionRealization.Binary.Plan
open Finset Graph Matrix
open scoped Classical
noncomputable section

variable {r : ℕ} {P : Type} [Fintype P] [DecidableEq P] (D : Plan r P)

lemma live_swap (p q : P) :
    p ∈ D.live ∧ q ∈ D.slots p ↔ q ∈ D.live ∧ p ∈ D.slots q :=
  ⟨fun h => D.reciprocal _ h.1 _ h.2, fun h => D.reciprocal _ h.1 _ h.2⟩

def indicator : Line P → ZMod 2 :=
  Sum.elim (Sym2.lift ⟨fun p q => if p ∈ D.live ∧ q ∈ D.slots p then 1 else 0,
    by intro p q; simp only [D.live_swap p q]⟩) (fun _ => 0)

@[simp] lemma tag_tip (p : P) : D.indicator (tip p) = 0 := rfl

lemma tag_edge (p q : P) :
    D.indicator (edge p q) = if p ∈ D.live ∧ q ∈ D.slots p then 1 else 0 := rfl

lemma tag_fan {p i} (hi : i ∈ fan p) :
    D.indicator i = if p ∈ D.live ∧ i ∈ D.S p then 1 else 0 := by
  rcases fan_cases hi with rfl | ⟨q,rfl⟩
  · simp
  simp [D.tag_edge]

lemma tag_ne {i} (hi : D.indicator i ≠ 0) :
    ∃ p ∈ D.live, ∃ q ∈ D.slots p, i = edge p q := by
  revert hi
  refine cases_line i (C := fun w => D.indicator w ≠ 0 →
    ∃ p ∈ D.live, ∃ q ∈ D.slots p, w = edge p q) ?_ ?_
  · intro p q h
    rw [D.tag_edge] at h
    split at h
    · rename_i hk
      exact ⟨p,hk.1,q,hk.2,rfl⟩
    contradiction
  · simp

lemma surjective (live : D.live.Nonempty) : Function.Surjective D.indicator := by
  obtain ⟨p,hp⟩ := live
  obtain ⟨q,hq⟩ := D.supported _ hp
  intro x
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x with rfl | rfl
  · exact ⟨_,D.tag_tip p⟩
  exact ⟨edge p q, by rw [D.tag_edge, if_pos ⟨hp,hq⟩]⟩

lemma parity_tag {V : Type} {b S : Finset V} (even : Even (b ∩ S).card)
    (a : V → ZMod 2) (he : ∀ i ∈ b, a i = if i ∈ S then 1 else 0) : ∑ i ∈ b, a i = 0 := by
  have eq : b.filter (· ∈ S) = b ∩ S := by ext i; simp
  rw [sum_congr rfl he, ← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨k,hk⟩ := even
  rw [hk,← two_mul,Nat.cast_mul, Nat.cast_ofNat,show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem valid : Presentation.Rel D.layout.C D.indicator := by
  rw [Layout.rel_iff]
  constructor
  · intro p b hb
    by_cases hp : p ∈ D.live
    · apply parity_tag ((D.local_blocks p).parity b hb)
      intro i hi
      simp only [D.tag_fan ((D.local_blocks p).parts.inside b hb hi), and_iff_right hp]
      split <;> rfl
    · refine sum_eq_zero fun i hi => ?_
      rw [D.tag_fan ((D.local_blocks p).parts.inside b hb hi), if_neg (fun h => hp h.1)]
  · intro i hi
    by_contra hn
    obtain ⟨p,hp,q,hq,rfl⟩ := D.tag_ne hn
    rw [D.complete hp hq] at hi
    omega

variable {A : Type} [AddCommGroup A] {a : Line P → A}
  (h : Presentation.Rel D.layout.C a)
include h

lemma off {p i} (hi : i ∈ fan p) (ho : i ∉ D.S p) : a i = 0 :=
  ((D.layout.rel_iff a).mp h).2 _ (D.deficit hi ho)

lemma common (p) : ∃ x : A, x + x = 0 ∧ ∀ q ∈ D.slots p, a (edge p q) = x := by
  obtain ⟨x,hx,k⟩ := (D.local_blocks p).collapse a (fun _ hi ho => D.off h hi ho)
    (((D.layout.rel_iff a).mp h).1 p)
  exact ⟨x,hx,fun q hq => k _ (D.slot_edge.mpr hq)⟩

lemma on_live {p t} (hp : p ∈ D.live) (ht : t ∈ D.live) {q u}
    (hq : q ∈ D.slots p) (hu : u ∈ D.slots t) : a (edge p q) = a (edge t u) := by
  choose g hg ge using D.common h
  have step (i) (hi : i ∈ D.live) (j) (hj : j ∈ D.slots i) : g i = g j := by
    rw [← ge _ _ hj, swap i j, ge _ _ (D.reciprocal _ hi _ hj).2]
  rw [ge _ _ hq,ge _ _ hu,D.connected g step _ hp _ ht]

lemma on_dead {p q} (hp : p ∉ D.live) (hq : q ∈ D.slots p) : a (edge p q) = 0 := by
  obtain ⟨x,hx,k⟩ := D.common h p
  obtain ⟨t,ht,hn⟩ := D.deficient p hp ⟨q,hq⟩
  rw [k _ hq,← k _ ht,swap p t]
  exact D.off h (p := t) (by simp) (by simpa using hn)

lemma vanish {i} (hi : D.indicator i = 0) : a i = 0 := by
  obtain ⟨p,hp⟩ := (stars D.positive D.points).covered i
  change i ∈ fan p at hp
  by_cases ins : i ∈ D.S p
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp ins
    apply D.on_dead h _ hq
    intro k
    rw [D.tag_edge, if_pos ⟨k,hq⟩] at hi
    contradiction
  exact D.off h hp ins

lemma factor_binary (live : D.live.Nonempty) :
    ∃ f : ZMod 2 →+ A, ∀ i, f (D.indicator i) = a i := by
  obtain ⟨p,hp⟩ := live
  obtain ⟨q,hq⟩ := D.supported _ hp
  obtain ⟨x,hx,hc⟩ := D.common h p
  have ht : (2 : ℕ) • x = 0 := by rw [two_nsmul,hx]
  refine ⟨Small.generate x ht,?_⟩
  intro i
  by_cases hz : D.indicator i = 0
  · rw [hz,map_zero,D.vanish h hz]
  obtain ⟨t,ht,u,hu,rfl⟩ := D.tag_ne hz
  rw [D.tag_edge, if_pos ⟨ht,hu⟩,Small.generate_one,← hc _ hq,D.on_live h hp ht hq hu]

omit h in
theorem identify (live : D.live.Nonempty) :
    ∃ e : Cok D.layout.Cᵀ ≃+ ZMod 2, ∀ i, e (cls D.layout.C i) = D.indicator i := by
  obtain ⟨f,hf⟩ := D.factor_binary (Presentation.canonical D.layout.C) live
  exact Presentation.identify _ D.valid (D.surjective live) f hf

omit h in
theorem trivial (dead : D.live = ∅) : Subsingleton (Cok D.layout.Cᵀ) := by
  have zero (i) : cls D.layout.C i = 0 := by
    apply D.vanish (Presentation.canonical _)
    by_contra hn
    obtain ⟨p,hp,_⟩ := D.tag_ne hn
    simp [dead] at hp
  have e : AddMonoidHom.id (Cok D.layout.Cᵀ) = 0 :=
    Presentation.ext _ fun i => zero i
  exact Small.subsingleton_of_zero fun x => DFunLike.congr_fun e x

end
end TorsionRealization.Binary.Plan
