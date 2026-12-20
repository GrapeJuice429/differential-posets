import BlocksSwitch

/-!
# Synchronization and quotient relations on a complete graph

Keep a single palette at all finite points, and apply the column swaps
at infinity. The reserve identifies all local homomorphisms. Comparing
the other colors at infinity with their opposite ends forces descent.
-/
namespace TorsionRealization.Round
open Finset Graph
open scoped Classical
noncomputable section
variable {A H G : Type} [AddCommGroup A] [AddCommGroup H] [AddCommGroup G]
  {π : A →+ H} {t n : ℕ}

namespace Batches
variable (b : Batches n t A) (s : Switch π t)

def dye (p : Point n) : ZMod n → A :=
  if p = none then b.read s.perm else b.base

lemma projects (p : Point n) (j) : π (b.dye s p j) = π (b.base j) := by
  unfold dye
  split
  · exact s.read_proj b j
  · rfl

lemma held (p : Point n) (v) : paint (b.dye s p) v = 0 ↔ paint b.base v = 0 := by
  refine cases_line v (C := fun x => paint (b.dye s p) x = 0 ↔ paint b.base x = 0) ?_ ?_
  · intro q x
    by_cases hn : q = x
    · simp [hn]
    rw [paint_edge _ hn,paint_edge _ hn,dye]
    split
    · exact b.zero_status _ _
    · rfl
  · intro q
    simp

lemma agree (p : Point n) (v) : π (paint b.base v) = π (paint (b.dye s p) v) := by
  refine cases_line v (C := fun x => π (paint b.base x) = π (paint (b.dye s p) x)) ?_ ?_
  · intro q x
    by_cases hn : q = x
    · simp [hn]
    rw [paint_edge _ hn,paint_edge _ hn,b.projects]
  · intro q
    simp

variable [NeZero n] (hn : Odd n)

theorem surj (hn : Odd n) : Function.Surjective (paint b.base) := by
  intro a
  by_cases ha : a = 0
  · exact ⟨tip none,ha.symm⟩
  let z : NZ A × Fin t := (⟨a,ha⟩,⟨0,lt_of_lt_of_le (by decide) b.room⟩)
  obtain ⟨q,hq,e⟩ := find hn none (b.code z)
  exact ⟨edge none q,by rw [paint_edge _ hq.symm,e,b.base_on]⟩

theorem count (hn : Odd n) (p : Point n) (a : A) (ha : a ≠ 0) :
    hits (fun v : fan p => paint (b.dye s p) v = a) = t := by
  rw [painted _ hn p a ha,dye]
  split
  · exact b.multiplicity _ a ha
  · exact b.multiplicity _ a ha

def plane (n : ℕ) [NeZero n] : Stars (n+1) (Point n) (Line (Point n)) :=
  stars (Nat.succ_pos n) (by rw [Fintype.card_option,ZMod.card])

def net : Core.Network (plane n) A where
  a p := paint (b.dye s p)
  live v := paint b.base v ≠ 0
  live_iff p v _ := not_congr (b.held s p v).symm
  deg_le := deg_bound _ _
  two v := by
    refine cases_line v (C := fun x => paint b.base x ≠ 0 → (plane n).deg x = 2) ?_ ?_
    · intro p q h
      have ne : p ≠ q := by rintro rfl; exact h (paint_loop _ _)
      exact edge_deg_ne _ _ ne
    · intro p h
      exact (h (paint_tip _ _)).elim

include hn in
theorem synchronize (g : Point n → A →+ G)
    (equal : ∀ p q, p ≠ q → g p (b.dye s p (color p q)) = g q (b.dye s q (color p q))) :
    (∀ p a, g p a = g none a) ∧ (∀ k, π k = 0 → g none k = 0) := by
  have all (p : Point n) (a : A) : g p a = g none a := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨j,hj⟩ := s.reserved b ⟨a,ha⟩
    refine connected j (fun u => g u a) ?_ hn p none
    intro u v ne hue
    obtain ⟨h₁,h₂⟩ := hj _ hue
    have k (w : Point n) : b.dye s w (color u v) = a := by
      unfold dye
      split
      · exact h₁
      · exact h₂
    simpa only [k] using equal _ _ ne
  refine ⟨all,s.kill _ ?_⟩
  intro i a
  obtain ⟨q,hq,e⟩ := find hn none (b.code (a,i))
  have h := equal _ _ hq.symm
  rw [e, all q,dye, if_pos rfl, dye,if_neg hq,b.on_code,b.base_on] at h
  exact h

include hn in
theorem forced (onto : Function.Surjective π) (f : Line (Point n) → G)
    (g : Point n → A →+ G)
    (hg : ∀ p v, v ∈ fan p → f v = g p (paint (b.dye s p) v)) :
    ∃ back : H →+ G, ∀ v, back (π (paint b.base v)) = f v := by
  have share (p q : Point n) (h : p ≠ q) :
      g p (b.dye s p (color p q)) = g q (b.dye s q (color p q)) := by
    rw [← paint_edge (b.dye s p) h, ← paint_edge (b.dye s q) h,
      ← hg p _ (by simp),← hg q _ (by simp)]
  obtain ⟨common,ker⟩ := b.synchronize s hn g share
  obtain ⟨back,hb⟩ := factor_onto π onto (g none) ker
  refine ⟨back,?_⟩
  intro v
  obtain ⟨p,hp⟩ := (plane n).covered v
  rw [b.agree s p v,hb,hg p v hp,common p]

end Batches
end
end TorsionRealization.Round
