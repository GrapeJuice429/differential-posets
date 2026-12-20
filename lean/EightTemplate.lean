import EightSchedule
import ExampleEight
import MarkedCarries

/-! # All three parameter-eight examples using literal copies of one schedule -/
namespace TorsionRealization.Eight.Chen
open Binary Finset Graph Matrix
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]

/-- At each star the six designated slots and the actual family of
blocks are simultaneous images under a single bijection. -/
def Copies (D : Plan 8 P) (L : Layout (stars D.positive D.points)) : Prop :=
  ∀ p, ∃ f : Slot → Line P, Chart univ (fan p) f ∧
    @image Slot (Line P) (Classical.typeDecidableEq _) f six = D.S p ∧ L.family p = rename f schedule

theorem install (D : Plan 8 P) (ns : ∀ p, (D.slots p).card = 6)
    (nm : ∀ p, D.marks p = ∅) (cost : ∀ p, D.save p = 26) :
    ∃ L : Layout (stars D.positive D.points), Copies D L ∧ OnRanks sizes L ∧
      (D.live = ∅ → Subsingleton (TorCok L.C) ∧ Subsingleton (TorCok (L.C * L.Cᵀ))) ∧
      (D.live.Nonempty → ∃ e : Cok L.Cᵀ ≃+ ZMod 2,
        Prefix.binaryWeight e = 3 * D.live.card) := by
  choose f c im using fun p => relabel (D.S_sub p) (by rw [Graph.size,D.points])
    (by rw [D.S_size,ns])
  have val (p) : Local (fan p) (D.S p) (D.M p) (rename (f p) schedule) ∧
      saving (rename (f p) schedule) = D.save p := by
    rw [cost,show D.M p = ∅ by simp [Plan.M,nm]]
    exact copy_valid (c p) (im p)
  let E : Plan 8 P := { D with schedule := some (fun p => ⟨_,val p⟩) }
  refine ⟨E.layout,fun p => ⟨f p,c p,im p,rfl⟩,?_,?_,?_⟩
  · have h := E.ranks
    have eq : (∑ p, E.save p) = 8 * saved 8 6 0 0 := by
      change (∑ p, D.save p) = _
      simp_rw [cost]
      rw [sum_const,card_univ,D.points,smul_eq_mul]
      rfl
    rw [eq] at h
    exact h
  · intro dead
    have t := E.trivial dead
    have e := torCokTranspose E.layout.C E.layout.injective
    have ht : Subsingleton (TorCok E.layout.C) := ⟨fun _ _ => e.injective (t.elim _ _)⟩
    exact ⟨ht,E.layout.toPrefix.gram_subsingleton ht⟩
  · intro live
    obtain ⟨e,he⟩ := E.identify live
    refine ⟨e,?_⟩
    have u : Prefix.labels e = E.indicator := funext he
    rw [Prefix.binaryWeight,u]
    have h := E.weight
    change 2 * (Small.active E.indicator).card = ∑ p ∈ D.live, (D.slots p).card at h
    simp_rw [ns] at h
    rw [sum_const,smul_eq_mul] at h
    omega

abbrev allEight : Plan 8 (Regular.Points 8 8) :=
  Regular.plan (h := 3) (by decide) (by decide) (by decide) (by decide)
abbrev seven : Plan 8 (Regular.Points 8 7) :=
  Regular.plan (h := 3) (by decide) (by decide) (by decide) (by decide)

def WithTemplate {G : Type} [AddCommGroup G] (D : Plan 8 P) (w : ℕ) (Y : Marked G) : Prop :=
  ∃ L : Layout (stars D.positive D.points), Copies D L ∧
    (∃ e : Cok L.Cᵀ ≃+ ZMod 2, Prefix.binaryWeight e = w) ∧ Carries sizes L Y

theorem common_template :
    (∃ L : Layout (stars directed.positive directed.points),
      Copies directed L ∧ OnRanks sizes L ∧
      Subsingleton (TorCok L.C) ∧ Subsingleton (TorCok (L.C * L.Cᵀ))) ∧
    WithTemplate allEight 24 (RankOne.plane 2 (by decide) 0) ∧
    WithTemplate seven 21 (squareCyclic 2 (by decide)) := by
  constructor
  · obtain ⟨L,c,h,z,_⟩ := install directed cycle_size (fun _ => rfl) (fun _ => rfl)
    exact ⟨L,c,h,z rfl⟩
  constructor
  · obtain ⟨L,c,h,_,b⟩ := install allEight (Regular.slot_size (h := 3) (by decide))
      (fun _ => rfl) (fun _ => rfl)
    have card : allEight.live.card = 8 := by
      change (Regular.live 8 8).card = _
      rw [Regular.live,card_image_of_injective _ Sum.inl_injective,card_univ,ZMod.card]
    obtain ⟨e,w⟩ := b (card_pos.mp (by rw [card]; decide))
    rw [card] at w
    obtain ⟨g⟩ := L.toPrefix.binary_hyperbolic e (by rw [w]; decide)
    exact ⟨L,c,⟨e,w⟩,h.carries g⟩
  · obtain ⟨L,c,h,_,b⟩ := install seven (Regular.slot_size (h := 3) (by decide))
      (fun _ => rfl) (fun _ => rfl)
    have card : seven.live.card = 7 := by
      change (Regular.live 8 7).card = _
      rw [Regular.live,card_image_of_injective _ Sum.inl_injective,card_univ,ZMod.card]
    obtain ⟨e,w⟩ := b (card_pos.mp (by rw [card]; decide))
    rw [card] at w
    obtain ⟨g⟩ := L.toPrefix.binary_cyclic e (by rw [w]; decide)
    exact ⟨L,c,⟨e,w⟩,h.carries g⟩

end
end TorsionRealization.Eight.Chen
