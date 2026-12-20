import WiringCounts

/-!
# Synchronization in the presence of moved edges

Both reserved factors for each nonzero label are left intact. Once the
local maps agree, the missing comparisons on moved edges follow from
the switch fixing their assigned columns.
-/
namespace TorsionRealization.Wiring.Supply
open Finset Graph Round
open scoped Classical
noncomputable section
variable {n y t : ℕ} {S A H G : Type} [AddCommGroup A] [Fintype A] [NeZero n]
  {Q : Requests A S} {b : Batches n t A} (D : Supply Q b y)
  [AddCommGroup H] [AddCommGroup G] {π : A →+ H} (s : Switch π t)

theorem synchronize (hn : Odd n) (hs : Quiet s) (g : Point n → A →+ G)
    (edge_eq : ∀ p q, p ≠ q →
      g p (D.ink (b.dye s p) (.inl (edge p q))) =
      g q (D.ink (b.dye s q) (.inl (edge p q)))) :
    (∀ p a, g p a = g none a) ∧ (∀ k, π k = 0 → g none k = 0) := by
  have eq (p q : Point n) (ne : p ≠ q) (h : ¬D.used p (color p q)) :
      g p (b.dye s p (color p q)) = g q (b.dye s q (color p q)) := by
    simpa only [D.actual _ ne,if_neg h] using edge_eq p q ne
  have common (p : Point n) (a : A) : g p a = g none a := by
    by_cases ha : a = 0
    · simp [ha]
    let z : NZ A := ⟨a,ha⟩
    let i : Fin t := ⟨0,lt_of_lt_of_le (by decide) b.room⟩
    let i' : Fin t := ⟨1,b.room⟩
    refine connected (b.code (z,i)) (fun x => g x a) ?_ hn p none
    intro u v ne h
    have one (l : Fin t) (hl : l.val < 2) (he : color u v = b.code (z,l)) :
        g u a = g v a := by
      have safe : ¬D.used u (color u v) := by
        rw [he]
        exact D.unspent _ _ _ (by have : 0 < Fintype.card A := Fintype.card_pos; omega)
      have read (x : Point n) : b.dye s x (b.code (z,l)) = a := by
        unfold Batches.dye
        split
        · rw [b.on_code]
          dsimp only
          rw [s.reserve _ hl]
          rfl
        · exact b.base_on _
      simpa only [he,read] using eq u v ne safe
    rcases h with h|h
    · exact one i (by change 0 < 2; decide) h
    · exact one i' (by change 1 < 2; decide) (h.trans (b.adj z).symm)
  refine b.synchronize s hn g ?_
  intro p q ne
  by_cases h : D.used p (color p q)
  · rw [D.fixed s hs h p,D.fixed s hs h q,common p,common q]
  exact eq p q ne h

variable [Fintype S]

lemma surjective (hn : Odd n) : Function.Surjective D.label := by
  intro a
  by_cases ha : a = 0
  · exact ⟨.inl (tip none),(D.endpt _ _).trans ha.symm⟩
  by_contra k
  have h := D.ordinary hn none a ha
  rw [hits.eq_zero.mpr (fun (v : star (group Q) (.inl (none : Point n))) e => k ⟨v,e⟩)] at h
  have := b.room
  omega

theorem descend (hn : Odd n) (hs : Quiet s) (onto : Function.Surjective π)
    (f : Vertex Q n → G) (g : Point n → A →+ G)
    (hg : ∀ p v, v ∈ star (group Q) (.inl p) → f v = g p (D.ink (b.dye s p) v)) :
    ∃ back : H →+ G, ∀ p v, v ∈ star (group Q) (.inl p) → back (π (D.label v)) = f v := by
  obtain ⟨common,ker⟩ := D.synchronize s hn hs g (by
    intro p q _
    rw [← hg p _ (by simp),← hg q _ (by simp)])
  obtain ⟨back,hb⟩ := factor_onto π onto (g none) ker
  refine ⟨back,?_⟩
  intro p v hv
  rw [D.projects s p,hb,hg _ _ hv,common p]

end
end TorsionRealization.Wiring.Supply
