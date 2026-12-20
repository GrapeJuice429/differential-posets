import SpreadFlexible
import BlocksSimultaneous

/-!
# Gluing the shifted stars and taking arbitrary quotients

This version retains the actual outside multiplicity (2) and the image
of every vertex in (3). All quotients use one original layout. For each
quotient the number of occurrences of each vertex at each individual
point is unchanged.
-/
namespace TorsionRealization.Core.Lines
open Direct Finset Round Matrix Graph Round.Batches
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] [Fintype A] {r t k : ℕ}

def Glued (A : Type) [AddCommGroup A] [Fintype A] (r t : ℕ) : Prop :=
  ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (_ : DecidableEq V) (S : Stars r P V)
    (p : P) (a : V → A) (L : Layout S),
    (∀ q, Local r (S.star q) a (L.family q) ∧
      (∀ v ∈ S.star q, a v = 0 → reps (L.family q) v = 1 + t * classes A) ∧
      (∀ v ∈ S.star q, a v ≠ 0 → reps (L.family q) v = 1 + r/2) ∧
      Presents (S.star q) a (L.family q)) ∧
    ∀ J : AddSubgroup A, ∃ M : Layout S, OneStar p L M ∧ OnRanks L.sizes M ∧
      L.Cᵀ * L.C = M.Cᵀ * M.C ∧
      (∀ q v, reps (M.family q) v = reps (L.family q) v) ∧
      Nonempty (TorCok M.C ≃+ (A ⧸ J)) ∧
      ∃ e : Cok M.Cᵀ ≃+ (A ⧸ J), ∀ v, e (cls M.C v) = QuotientAddGroup.mk' J (a v)

theorem glue (ha : 3 ≤ Fintype.card A) (ht : Fintype.card A < t) (odd : Odd t)
    (hr : r = Fintype.card A * (t-1))
    (star : ∀ {V : Type} {S : Finset V} {a : V → A}, S.card = r+1 →
      (∀ b, b ≠ 0 → hits (fun v : S => a v = b) = t) →
      ∃ B, Local r S a B ∧ (∀ v ∈ S, a v = 0 → reps B v = 1 + t * classes A) ∧
        (∀ v ∈ S, a v ≠ 0 → reps B v = 1 + r/2) ∧ Presents S a B) :
    Glued A r t := by
  have cap : (Fintype.card A - 1) * t + 1 ≤ r := by
    rw [hr,Nat.mul_sub_left_distrib,Nat.sub_mul,mul_one,one_mul]
    have := Nat.mul_le_mul_right t (by omega : 1 ≤ Fintype.card A)
    rw [one_mul] at this
    omega
  have ev : Even r := by
    rw [hr]
    apply Even.mul_left
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at odd
    omega
  cases r with
  | zero => omega
  | succ n =>
    rw [Nat.even_iff] at ev
    haveI : NeZero n := ⟨by omega⟩
    have hn : Odd n := by rw [Nat.odd_iff]; omega
    let b : Batches n t A := Batches.consecutive (by omega) (by omega)
    have count (p : Point n) (a : A) (ha : a ≠ 0) :
        hits (fun v : fan p => paint b.base v = a) = t :=
      (painted b.base hn p a ha).trans (b.multiplicity _ a ha)
    choose F L out using (fun p : Point n => star ((plane n).size p) (count p))
    let N := b.net (unchanged A t)
    have base : ∀ p, Local (n+1) ((plane n).star p) (N.a p) (F p) := by
      intro p
      have e : N.a p = paint b.base := by
        change paint (b.dye (unchanged A t) p) = _
        unfold Batches.dye
        split <;> rfl
      rw [e]
      exact L p
    let B := N.layout base
    refine ⟨Point n,Line (Point n),inferInstance,inferInstance,inferInstance,plane n,none,paint b.base,B,
      fun p => ⟨L p,out p⟩,?_⟩
    intro J
    let π := QuotientAddGroup.mk' J
    obtain ⟨s⟩ := switching π ha ht
    obtain ⟨u⟩ := Move.matching ((plane n).star none) (paint b.base) ((b.net s).a none)
      (fun v _ => b.held s _ v)
      (fun a ha => (count none a ha).trans (b.count s hn none a ha).symm)
    let M := B.changeAt u (L none)
    have fresh (p : Point n) : Local (n+1) ((plane n).star p) ((b.net s).a p) (M.family p) := by
      by_cases hp : p = none
      · subst p
        change Local _ _ _ (B.atOne u none)
        rw [Layout.atOne,if_pos rfl]
        exact u.move (L none)
      change Local _ _ (paint (b.dye s p)) (B.atOne u p)
      rw [Layout.atOne,if_neg hp,Batches.dye,if_neg hp]
      exact L p
    obtain ⟨e,he⟩ := b.identify s hn (QuotientAddGroup.mk'_surjective J) fresh
    have sw := B.one u (L none)
    exact ⟨M,sw,sw.occurs,B.same_gram M,B.same_counts u (L none),
      ⟨(torCokTranspose M.C M.injective).trans e⟩,e,he⟩

theorem glue_midpoint [NeZero t]
    (e : Two A ≃+ (Fin (2*k) → ZMod 2)) (ha : 3 ≤ Fintype.card A)
    (ht : Fintype.card A < t) (odd : Odd t)
    (sts : 3 ∣ Fintype.card A → Nonempty (Steiner (ZMod t))) :
    Glued A (Fintype.card A * (t-1)) t :=
  glue ha ht odd rfl (fun size count => midpoint_star e ha ht odd sts size count)

theorem glue_affine {j : ℕ}
    (e : Two A ≃+ (Fin (2*k) → ZMod 2)) (ha : 3 ≤ Fintype.card A)
    (ht : Fintype.card A + 1 ≤ 3^j) :
    Glued A (parameter A j) (3^j) := by
  obtain ⟨O,h0,hO,_⟩ := shifts ha ht
  refine glue ha ht ((by decide : Odd 3).pow) rfl ?_
  intro V S a size count
  obtain ⟨F,L,_,h⟩ := star e ha ht O h0 hO size count
  exact ⟨F,L,h⟩

end
end TorsionRealization.Core.Lines
