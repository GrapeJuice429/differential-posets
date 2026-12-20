import WiringLabels

/-!
# Conservation of label counts

The partial bijection at a core point moves a label to a cross edge
without loss. Each special star has exactly the required sign counts.
-/
namespace TorsionRealization.Wiring.Supply
open Finset Graph Round Special
open scoped Classical
noncomputable section
variable {n y t : ℕ} {S A : Type} [AddCommGroup A] [Fintype A] [NeZero n]
  {Q : Requests A S} {b : Batches n t A} (D : Supply Q b y) [Fintype S]

lemma moved (p : Point n) (f : ZMod n → A)
    (hf : ∀ j, D.used p j → f j = b.base j) (a : A) (ha : a ≠ 0) :
    hits (fun u => D.value p u = a) = hits (fun j => D.used p j ∧ f j = a) := by
  let R (u : Site Q) (j : ZMod n) := D.moves p u j ∧ f j = a
  have eq {u j} (m : D.moves p u j) : D.value p u = f j :=
    (D.value_of m).trans (hf j ⟨u,m⟩).symm
  have h₁ (u : Site Q) : hits (R u) = if D.value p u = a then 1 else 0 := by
    split
    · rename_i e
      obtain ⟨j,m⟩ := D.has_move (show D.value p u ≠ 0 by rwa [e])
      exact hits.eq_one.mpr ⟨j,⟨m,(eq m).symm.trans e⟩,fun _ w => D.right_unique w.1 m⟩
    · rename_i e
      exact hits.eq_zero.mpr fun _ w => e ((eq w.1).trans w.2)
  have h₂ (j : ZMod n) : hits (fun u => R u j) = if D.used p j ∧ f j = a then 1 else 0 := by
    split
    · rename_i e
      obtain ⟨⟨u,m⟩,h⟩ := e
      exact hits.eq_one.mpr ⟨u,⟨m,h⟩,fun _ w => D.left_unique w.1 m⟩
    · rename_i e
      exact hits.eq_zero.mpr fun u w => e ⟨⟨u,w.1⟩,w.2⟩
  calc
    hits _ = ∑ u, hits (R u) := by
      unfold hits
      exact sum_congr rfl fun u _ => (h₁ u).symm
    _ = ∑ j, hits (fun u => R u j) := sum_comm
    _ = hits _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [h₂]
      split <;> simp_all

lemma conserve (hn : Odd n) (p : Point n) (f : ZMod n → A)
    (hf : ∀ j, D.used p j → f j = b.base j)
    (a : A) (ha : a ≠ 0) :
    hits (fun v : star (group Q) (.inl p) => D.ink f v = a) = hits (fun j => f j = a) := by
  let k (l : Line (Point n)) := D.ink f (.inl l) = a
  have h : hits (fun l : fan p => k l) = hits (fun j => ¬ D.used p j ∧ f j = a) := by
    rw [count_fan p (a := k) (by simp [k,Ne.symm ha]) (by simp [k,Ne.symm ha])]
    have he := hits.equiv (atPoint hn p) (p := fun q => k (edge p q))
      (q := fun j => ¬ D.used p j ∧ f j = a) (by
        intro q
        change D.ink f (.inl (edge p q)) = a ↔ ¬ D.used p (color p q) ∧ f (color p q) = a
        rw [D.actual f q.2.symm]
        by_cases e : D.used p (color p q) <;> simp [e,Ne.symm ha])
    refine Eq.trans ?_ he
    congr 1
    exact Subsingleton.elim _ _
  have sum : hits (fun v : star (group Q) (.inl p) => D.ink f v = a) =
      hits (fun l : fan p => k l) + hits (fun u => D.value p u = a) := by
    unfold hits k
    rw [sum_coe_sort (star (group Q) (.inl p)) (fun v => if D.ink f v = a then 1 else 0),
      sum_left, sum_coe_sort (fan p) (fun v => if D.ink f (.inl v) = a then 1 else 0)]
    rfl
  rw [sum,h,D.moved p f hf a ha]
  unfold hits
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : D.used p j <;> simp [e]

lemma ordinary (hn : Odd n) (p : Point n) (a : A) (ha : a ≠ 0) :
    hits (fun v : star (group Q) (.inl p) => D.label v = a) = t :=
  (D.conserve hn p b.base (fun _ _ => rfl) a ha).trans (b.multiplicity _ a ha)

lemma changed {H : Type} [AddCommGroup H] {π : A →+ H} (s : Switch π t) (hs : Quiet s)
    (hn : Odd n) (p : Point n) (a : A) (ha : a ≠ 0) :
    hits (fun v : star (group Q) (.inl p) => D.ink (b.dye s p) v = a) = t := by
  rw [D.conserve hn p _ (fun _ h => D.fixed s hs h p) a ha, Batches.dye]
  split <;> exact b.multiplicity _ a ha

lemma right (u : Site Q) (z : Tag) (hz : Tag.blank ≠ z) :
    hits (fun v : star (group Q) (P := Point n) (.inr u) => D.tags v = z) =
      hits (fun p => D.cross p u = z) +
        if (if Q.exceptional (group Q u).1 then Tag.apex else .blank) = z then 1 else 0 := by
  let g (v : Vertex Q n) := @ite ℕ (D.tags v = z) (Classical.propDecidable _) 1 0
  rw [show hits (fun v : star (group Q) (P := Point n) (.inr u) => D.tags v = z) =
    ∑ v ∈ star (group Q) (.inr u), g v from sum_coe_sort _ g, sum_right]
  have e (a : Site Q) : g (.inr (.inr (.inr (link (group Q) u a)))) = 0 := if_neg hz
  simp_rw [e,sum_const_zero,add_zero]
  congr 1
  unfold g
  simp only [tags]
  split_ifs <;> simp_all

lemma special (u : Site Q) : Counts y (Q.exceptional (group Q u).1)
    (star (group Q) (.inr u)) D.tags := by
  constructor
  · rw [D.right _ _ (by decide),hits.congr (fun p => D.cross_pos p u),D.count]
    simp [demand]
    split <;> decide
  · rw [D.right _ _ (by decide),hits.congr (fun p => D.cross_neg p u),D.count]
    simp [demand,group]
    split <;> decide
  · rw [D.right _ _ (by decide),hits.eq_zero.mpr (fun p => D.cross_apex p u),zero_add]
    split <;> simp

end
end TorsionRealization.Wiring.Supply
