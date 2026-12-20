import CritSmall
import CritCorrections
import CritResultant
import CritFactorList
import CritLocalTheorem
import CritIntegral

/-!
# Invariant factors for the standard tower

The matrix family is specified by polynomial remainders. Its entries in
the list retain all multiplicities even when the same matrix is used
more than once. The final divisibility chain includes any trivial factors.
-/
namespace Critical.Standard
open Virtual Reading
open scoped Classical
noncomputable section

variable (H : Type) [Group H] [Fintype H] {n : ℕ}

theorem invariant_factors (w : WordSum n) :
    let p := Young.ranks (Nat.card (ConjClasses H))
    let r := Fintype.card H
    let A := matrices p r n (w.poly r)
    (Finset.univ.image A).card ≤ n+1 ∧
    (∀ i, (A i).size ≤ n ∧ (A i).matrix.det ≠ 0) ∧
    ∃ t, Relation.ReflTransGen (fun a b => Combine.Step b a) (flatten A) t ∧
      DivChain (t ∘ Tuple.sort t) ∧
      Nonempty (K (V H w) ≃ₗ[ℤ] Invariants (t ∘ Tuple.sort t)) := by
  have hp := Young.ranks_zero (Nat.card (ConjClasses H))
  have h : TopValue (Fintype.card H) n (w.poly (Fintype.card H)) :=
    w.strict_top Fintype.card_pos
  obtain ⟨t,ht,hc,he⟩ := factors hp h
  exact ⟨Reading.distinct hp _ _ _,fun i => ⟨Reading.size hp _ _ _ i,nonsingular hp h i⟩,
    t,ht,hc,⟨(critical_group H w).some.trans he.some⟩⟩

theorem single_sizes (w : Walk n n) (hw : 0 < w.downs) :
    let p := Young.ranks (Nat.card (ConjClasses H))
    let r := Fintype.card H
    let A := matrices p r n ((WordSum.single w hw).poly r)
    (A none).size ≤ w.downs - 1 ∧ ∀ i, (A (some i)).size ≤ w.downs := by
  dsimp only
  rw [WordSum.single_poly]
  exact ⟨word_size w hw _ none,fun i => word_size w hw _ (some i)⟩

end
end Critical.Standard
