import MarkedElementary
import MarkedActual

/- Test necessity and sufficiency using deliberately close targets. Both cyclic forms below
   have identical underlying group and *identical* marked subgroup, yet no isometry.
   The other examples exercise independent failure conditions and degenerate cases. -/
namespace TorsionRealization.Direct
open TorsionRealization Matrix Function
open scoped Classical
noncomputable section

abbrev four := ZMod 4
def pos : Marked four := squareCyclic 2 (by decide)
def neg : Marked four where
  H := pos.H
  form := -pos.form
  symm := by intro x y; change -pos.form x y = -pos.form y x; exact congrArg Neg.neg (pos.symm x y)
  perfect := by
    constructor
    · intro x y h
      exact pos.perfect.1 (neg_inj.mp h)
    · intro f
      obtain ⟨x,hx⟩ := pos.perfect.2 (-f)
      refine ⟨x, ?_⟩
      change -pos.form x = f
      rw [hx,neg_neg]
  self_perp := by
    intro x
    rw [pos.self_perp]
    exact forall_congr' fun y => (neg_eq_zero (a := pos.form x y)).symm

theorem inequivalent : pos.H = neg.H ∧ ¬Nonempty (Isometry pos neg) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨e⟩
  have eq := e.pairing 1 1
  change -zchar 4 (e.toAddEquiv 1 * e.toAddEquiv 1) = zchar 4 (1 * 1) at eq
  rw [← map_neg,mul_one] at eq
  have h : ∀ x : ZMod 4, -(x*x) ≠ 1 := by decide
  exact h _ (zchar_injective (by decide : 0 < 4) eq)

def signs : Bool → Marked four
  | true => pos
  | false => neg

theorem both_signs :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℕ, 0 < r → L ∣ r →
    ∃ (a : ℕ → ℕ) (q : Bool → ExampleOrder r a),
      (∀ i, Nonempty (Isometry (ordinaryMarked (q i).o) (signs i))) ∧
      ¬Nonempty (Isometry (ordinaryMarked (q true).o) (ordinaryMarked (q false).o)) := by
  obtain ⟨L,hL,h⟩ := simultaneous_marked (A := fun _ : Bool => four) signs
  refine ⟨L,hL,?_⟩
  intro r hr dv
  obtain ⟨a,q,f⟩ := (h r hr dv).orders
  refine ⟨a,q,f,?_⟩
  rintro ⟨e⟩
  exact inequivalent.2 ⟨((f true).some.symm.trans e).trans (f false).some⟩

theorem reject_wrong_mark : ¬RealizesTriple (zform 4) ⊤ := by
  intro h
  have perp := ((realization_iff _ _).mp h).2.2.2
  have hz : zform 4 1 1 = 0 := (perp 1).mp (AddSubgroup.mem_top _) ⟨1, AddSubgroup.mem_top _⟩
  exact (by decide : (1 : ZMod 4) * 1 ≠ 0) ((zform_zero_iff (by decide) _ _).mp hz)

theorem reject_degenerate : ¬RealizesTriple (G := four) 0 ⊤ := by
  intro h
  have hi := ((realization_iff _ _).mp h).2.2.1.1
  exact (by decide : (0 : four) ≠ 1) (hi rfl)

theorem reject_infinite :
    ¬ ∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Differential.Ordinary r p X),
      Nonempty (torsion (incidenceZ o 2 * (incidenceZ o 2)ᵀ) ≃+ ℤ) := by
  intro e
  have h := ((gram_torsion_iff ℤ).mp e).1
  exact not_finite ℤ

theorem reject_nonsquare :
    ¬ ∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Differential.Ordinary r p X),
      Nonempty (torsion (incidenceZ o 2 * (incidenceZ o 2)ᵀ) ≃+ ZMod 6) := by
  intro e
  obtain ⟨n,hn⟩ := ((gram_torsion_iff (ZMod 6)).mp e).2
  rw [Nat.card_eq_fintype_card,ZMod.card] at hn
  by_cases he : n ≤ 2
  · have := Nat.mul_le_mul he he
    omega
  · have := Nat.mul_le_mul (show 3 ≤ n by omega) (show 3 ≤ n by omega)
    omega

theorem unequal_odd_exponents :
    ∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Differential.Ordinary r p X),
      Nonempty (torsion (incidenceZ o 2 * (incidenceZ o 2)ᵀ) ≃+ (ZMod 3 × ZMod 27)) := by
  apply (gram_torsion_iff _).2
  refine ⟨inferInstance,9,?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card,ZMod.card]

theorem empty_list :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℕ, 0 < r → L ∣ r →
      TogetherMarked (A := fun _ : Empty => four) r (fun _ => pos) :=
  simultaneous_marked _

theorem all_trivial_list :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℕ, 0 < r → L ∣ r →
      TogetherMarked (A := fun _ : Fin 3 => ZMod 1) r (fun _ => Marked.trivial _) :=
  simultaneous_marked _
end
end TorsionRealization.Direct
