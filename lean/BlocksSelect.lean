import BlocksShared
import BlocksBound

/-!
# Realizing all quotients at one parameter, with a single switchable star
-/
namespace TorsionRealization
open Finset Matrix
open scoped Classical
noncomputable section
variable {P V A H : Type} [Fintype P] [Fintype V] [AddCommGroup A] [AddCommGroup H]
  {r : ℕ} {S : Stars r P V}

namespace Layout
variable (L : Layout S) {p : P} {a b : V → A} (u : Move (S.star p) a b)
  (h : Core.Local r (S.star p) a (L.family p))

def atOne (q : P) : Finset (Finset V) :=
  if q = p then rename u.perm (L.family p) else L.family q

include h u in
lemma same_counts (q : P) (v : V) : reps (L.atOne u q) v = reps (L.family q) v := by
  unfold atOne
  split
  · subst q
    exact u.unchanged h v
  · rfl

def changeAt (h : Core.Local r (S.star p) a (L.family p)) : Layout S where
  family := L.atOne u
  partitions q := by
    unfold atOne
    split
    · subst q
      exact (u.move h).pp
    exact L.partitions q
  capacity v := by
    simp_rw [L.same_counts u h]
    exact L.capacity v

theorem one : OneStar p L (L.changeAt u h) := by
  refine ⟨fun q e => if_neg e, ⟨u.perm,u.off,if_pos rfl⟩,?_⟩
  funext v
  change r + S.deg v - (∑ q, reps (L.atOne u q) v) = _
  simp_rw [L.same_counts u h]
  rfl

end Layout

/-- One set of lower ranks, a choice of local blocks before any change,
and a fixed label at each vertex. Every quotient can be selected by
permuting a single star. -/
structure Common (r : ℕ) (A : Type) [AddCommGroup A] where
  P : Type
  V : Type
  [fp : Fintype P]
  [fv : Fintype V]
  [dv : DecidableEq V]
  stars : Stars r P V
  pin : P
  original : Layout stars
  tag : V → A
  select : ∀ {H : Type} [AddCommGroup H] (π : A →+ H), Function.Surjective π →
    ∃ L : Layout stars, OneStar pin original L ∧
    ∃ e : Cok L.Cᵀ ≃+ H, ∀ v, e (cls L.C v) = π (tag v)

attribute [instance] Common.fp Common.fv Common.dv

namespace Round
variable {n : ℕ} [NeZero n] {t : ℕ}

def unchanged (A : Type) [AddCommGroup A] (t : ℕ) : Switch (AddMonoidHom.id A) t where
  perm _ := Equiv.refl _
  reserve _ _ := rfl
  proj _ _ := rfl
  kill := fun g _ k h => by change k = 0 at h; rw [h,map_zero]

namespace Batches
open Graph
variable (b : Batches n t A) (hn : Odd n) [Fintype A]
  {X : Type} [Fintype X] (m : Core.Model (n+1) A X)

include b hn m in
theorem common (dt : t = Fintype.card X) : Nonempty (Common (n+1) A) := by
  have count (p : Point n) (a : A) (ha : a ≠ 0) :
      hits (fun v : fan p => paint b.base v = a) = t :=
    (painted b.base hn p a ha).trans (b.multiplicity _ a ha)
  have ex (p : Point n) : ∃ F, Core.Local (n+1) ((plane n).star p) (paint b.base) F :=
    m.realize ((plane n).size p) fun a ha => (count p a ha).trans dt
  choose F L using ex
  let N := b.net (unchanged A t)
  have base : ∀ p, Core.Local (n+1) ((plane n).star p) (N.a p) (F p) := by
    intro p
    have e : N.a p = paint b.base := by
      change paint (b.dye (unchanged A t) p) = _
      unfold dye
      split <;> rfl
    rw [e]
    exact L p
  let L₀ := N.layout base
  refine ⟨⟨Point n,Line (Point n),plane n,none,L₀,paint b.base,?_⟩⟩
  intro H _ π onto
  obtain ⟨s⟩ := switching π m.large (dt.symm ▸ m.room_index)
  obtain ⟨u⟩ := Move.matching ((plane n).star none) (paint b.base) ((b.net s).a none)
    (fun v _ => b.held s _ v)
    (fun a ha => (count none a ha).trans (b.count s hn none a ha).symm)
  let M := L₀.changeAt u (L none)
  refine ⟨M,L₀.one u (L none),?_⟩
  have fresh (p : Point n) : Core.Local (n+1) ((plane n).star p) ((b.net s).a p) (M.family p) := by
    by_cases hp : p = none
    · subst p
      change Core.Local _ _ _ (L₀.atOne u none)
      rw [Layout.atOne,if_pos rfl]
      exact u.move (L none)
    change Core.Local _ _ (paint (b.dye s p)) (L₀.atOne u p)
    rw [Layout.atOne,if_neg hp,dye,if_neg hp]
    exact L p
  have eq : M = (b.net s).layout fresh := rfl
  rw [eq]
  exact b.identify s hn onto fresh

end Batches
end Round

namespace Core.Model
variable [Fintype A] {X : Type} [Fintype X] (m : Model r A X)
include m

theorem common (ev : Even r) : Nonempty (Common r A) := by
  have hr := m.parameter_lower
  have cap := m.colors
  cases r with
  | zero => omega
  | succ n =>
    haveI : NeZero n := ⟨by omega⟩
    have hn : Odd n := by rw [Nat.odd_iff]; rw [Nat.even_iff] at ev; omega
    let b : Round.Batches n (Fintype.card X) A :=
      Round.Batches.consecutive (by have := m.indices; omega) (by omega)
    exact b.common hn m rfl

end Core.Model
end
end TorsionRealization
