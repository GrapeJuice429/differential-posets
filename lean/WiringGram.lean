import WiringSums

/-!
# Exact weight formula for a marked network

A normal pair contributes 6y+2. An exceptional group contributes 18y+11
because each of two triples shares a single active vertex. We divide the
integer double count before passing to any congruence.
-/
namespace TorsionRealization.Wiring.Supply
open Finset Graph Round Special
open scoped Classical
noncomputable section
variable {n y t : ℕ} {S A : Type} [AddCommGroup A] [Fintype A] [NeZero n]
  {Q : Requests A S} {b : Batches n t A} (D : Supply Q b y)
  (F : A → ℤ) (hz : F 0 = 0) (hs : ∀ s, F (-Q.label s) = F (Q.label s))

def edgeCount (y : ℕ) (ex : Bool) : ℤ := 6*y+2 + if ex then 1 else 0
def contribution (y : ℕ) (ex : Bool) : ℤ := if ex then 18*y+11 else 6*y+2

include hz hs in
lemma cross_sum (x : Site Q) : (∑ p, F (D.value p x)) =
    edgeCount y (Q.exceptional (group Q x).1) * F (Q.label (group Q x).1) := by
  let a := Q.label (group Q x).1
  have split (p : Point n) : F (D.value p x) =
      @ite ℤ (D.cross p x = .pos) (Classical.propDecidable _) (F a) 0 +
      @ite ℤ (D.cross p x = .neg) (Classical.propDecidable _) (F a) 0 := by
    have k := D.cross_apex p x
    unfold value
    cases e : D.cross p x <;> simp [e,weight,hz,hs,a] at k ⊢
  simp_rw [split]
  rw [sum_add_distrib,weighted (fun p => D.cross p x = .pos) (F a),
    weighted (fun p => D.cross p x = .neg) (F a),hits.congr (fun p => D.cross_pos p x),
    hits.congr (fun p => D.cross_neg p x),D.count,D.count]
  simp only [demand,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,add_zero,
    group,a,edgeCount]
  split <;> push_cast <;> ring

variable [Fintype S]

include hz in
lemma core_sum (hn : Odd n) (p : Point n) :
    (∑ v ∈ star (group Q) (.inl p), F (D.label v)) = (t:ℤ) * ∑ a, F a := by
  rw [← sum_coe_sort _ (fun v => F (D.label v))]
  exact uniform (fun v : star (group Q) (.inl p) => D.label v) F hz t (D.ordinary hn p)

include hz hs in
lemma doubled (hn : Odd n) :
    2 * (∑ v, F (D.label v)) =
      ((n : ℤ)+1) * (t * ∑ a, F a) +
      2 * ∑ s, contribution y (Q.exceptional s) * F (Q.label s) := by
  have e := across (group Q) (P := Point n) (fun v => F (D.label v))
    (fun p => by simp only [label,D.endpt,hz])
    (fun p => by simp only [label,D.loop,hz]) (fun _ => hz)
  have ec (x : Site Q) : (∑ p, F (D.label (.inr (.inl (p,x))))) =
      edgeCount y (Q.exceptional (group Q x).1) * F (Q.label (group Q x).1) :=
    D.cross_sum F hz hs x
  have eh (s : S × Bool) : F (D.label (.inr (.inr (.inl s)))) =
      (if Q.exceptional s.1 then 1 else 0) * F (Q.label s.1) := by
    simp only [label,ink]
    split <;> simp [hz]
  rw [e]
  simp_rw [D.core_sum F hz hn,ec,eh]
  rw [sum_const,card_univ,Fintype.card_option,ZMod.card,nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one,by_pair Q (fun s => edgeCount y (Q.exceptional s) * F (Q.label s)),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,← two_mul]
  rw [add_assoc,← mul_add,← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun s _ => ?_
  simp only [pairs,edgeCount,contribution]
  split <;> push_cast <;> ring

include hz hs in
theorem total (hn : Odd n) :
    (∑ v, F (D.label v)) =
      (↑(n/2+1 : ℕ) : ℤ) * (t * ∑ a, F a) +
      ∑ s, contribution y (Q.exceptional s) * F (Q.label s) := by
  have e : ((n:ℤ)+1) = 2 * (↑(n/2+1 : ℕ) : ℤ) := by
    rw [Nat.odd_iff] at hn
    omega
  have h := D.doubled F hz hs hn
  rw [e,mul_assoc,← mul_add] at h
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) h

end
end TorsionRealization.Wiring.Supply
