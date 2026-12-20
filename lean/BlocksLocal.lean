import BlocksChart

/-! # The local presentation theorem in arbitrary coordinates -/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section
variable {V A X G : Type} [AddCommGroup A] [Fintype A] [Fintype X] [AddCommGroup G]
  {r : ℕ}

lemma PairPartition.valid_congr {S : Finset V} {F : Finset (Finset V)}
    (pp : PairPartition S F) {f g : V → G} (eq : ∀ v ∈ S, f v = g v) :
    Valid F f ↔ Valid F g := by
  have h (b) (hb : b ∈ F) : ∑ v ∈ b, f v = ∑ v ∈ b, g v :=
    sum_congr rfl fun v hv => eq v (pp.inside _ hb hv)
  exact ⟨fun hf b hb => (h b hb).symm.trans (hf b hb),
    fun hg b hb => (h b hb).trans (hg b hb)⟩

omit [Fintype A] in
lemma Valid.map {F : Finset (Finset V)} {f : V → A} (h : Valid F f)
    (π : A →+ G) : Valid F (π ∘ f) := by
  intro b hb
  simpa [map_sum] using congrArg π (h b hb)

namespace Core

/-- Common parameters. A single model can be used at all core points. -/
structure Model (r : ℕ) (A X : Type) [AddCommGroup A] [Fintype A] [Fintype X] where
  sts : Rule A X
  O : Finset X
  large : 3 ≤ Fintype.card A
  nzsum : ∑ a : A, a = 0
  room : 2 ≤ O.card
  balance : O.card + Fintype.card A = Fintype.card X + 1
  param : r = Fintype.card A * (Fintype.card X - 1)

lemma Model.indices (m : Model r A X) : 4 ≤ Fintype.card X := by
  have := m.room
  have := m.large
  have := m.balance
  omega

/-- A local system of relations, with counts at all vertices. -/
structure Local (r : ℕ) (S : Finset V) (a : V → A) (F : Finset (Finset V)) : Prop where
  pp : PairPartition S F
  sat : ∀ v ∈ S, a v ≠ 0 → 2 * reps F v = r + 2
  low : ∀ v ∈ S, a v = 0 → 2 * reps F v < r + 2
  valid : Valid F a
  universal : ∀ {G : Type} [AddCommGroup G] (f : V → G), Valid F f →
    (∀ v ∈ S, a v = 0 → f v = 0) → ∃ g : A →+ G, ∀ v ∈ S, f v = g (a v)

variable (m : Model r A X) {S : Finset V} {a : V → A}

theorem Model.transport {e : A × X → V} (he : Chart (slots A m.O) S e)
    (eq : ∀ i ∈ slots A m.O, a (e i) = i.1) :
    Local r S a (rename e (trimmed m.sts m.O)) := by
  have pp := partition m.sts m.O m.large m.room
  refine ⟨he.move pp,?_,?_,?_,?_⟩
  · intro v hv h
    obtain ⟨i,hi,rfl⟩ := he.cover hv
    rw [pp.reps_map he.inj hi]
    conv => rhs; rw [m.param]
    exact active _ _ m.large m.room i (fun k => h ((eq i hi).trans k))
  · intro v hv h
    obtain ⟨i,hi,rfl⟩ := he.cover hv
    rw [pp.reps_map he.inj hi]
    conv => rhs; rw [m.param]
    exact outside _ _ m.large m.room m.indices i ((eq i hi).symm.trans h)
  · apply (pp.sum_rename he.inj a).mpr
    exact (pp.valid_congr (f := a ∘ e) (g := Prod.fst) eq).mpr (labels _ _ m.nzsum)
  · intro G _ f hf hz
    let k (i : A × X) := if i ∈ slots A m.O then f (e i) else 0
    have hk (i) (hi : i ∈ slots A m.O) : k i = f (e i) := if_pos hi
    have vk : Valid (trimmed m.sts m.O) k :=
      (pp.valid_congr (g := f ∘ e) hk).mpr ((pp.sum_rename he.inj f).mp hf)
    have zk (x : X) : k (0,x) = 0 := by
      by_cases hi : ((0 : A), x) ∈ slots A m.O
      · rw [hk _ hi]
        exact hz _ (he.inside hi) (eq _ hi)
      exact if_neg hi
    obtain ⟨g,hg⟩ := factor _ _ vk zk m.room
    refine ⟨g,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := he.cover hv
    rw [eq i hi, ← hg i, hk i hi]

include m in
theorem Model.realize (size : S.card = r + 1)
    (count : ∀ b, b ≠ 0 → hits (fun v : S => a v = b) = Fintype.card X) :
    ∃ F, Local r S a F := by
  obtain ⟨e,he,eq⟩ := chart m.O m.large m.balance S a (by rw [size, m.param]) count
  exact ⟨_,m.transport he eq⟩

end Core
end
end TorsionRealization
