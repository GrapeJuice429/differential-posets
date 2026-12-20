import TorsionCyclic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Square order is sufficient

Decompose a finite abelian group into prime-power cyclic factors. For every
prime the total exponent is even. Remove an even exponent, or remove two odd
exponents for the same prime, and apply the local marked forms. This argument
does not require the odd exponents in a pair to be equal.
-/

namespace TorsionRealization
noncomputable section

namespace SquareOrder

theorem even_exponent {p e : ℕ} (hp : p.Prime) (he : Even e) :
    Nonempty (Marked (ZMod (p ^ e))) := by
  obtain ⟨a, rfl⟩ := he
  rw [pow_add, ← sq]
  exact ⟨squareCyclic _ (pow_pos hp.pos a)⟩

theorem odd_exponents {p q e f : ℕ} (hp : p.Prime) (hpq : q = p)
    (he : Odd e) (hf : Odd f) : Nonempty (Marked (ZMod (p ^ e) × ZMod (q ^ f))) := by
  subst q
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := hf
  have h (k : ℕ) : p ^ (2 * k + 1) = (p ^ k)^2 * p := by
    rw [pow_succ, mul_comm 2 k, pow_mul]
  rw [h, h]
  exact ⟨oppositePair _ _ _ (pow_pos hp.pos a) (pow_pos hp.pos b) hp.pos⟩

variable {I : Type} [Fintype I]

/-- Parity of the total exponent for every prime. -/
theorem total_even (p e : I → ℕ) (hp : ∀ i, (p i).Prime)
    (h : IsSquare (∏ i, p i ^ e i)) (q : ℕ) :
    Even (∑ i, if p i = q then e i else 0) := by
  have hfac : (∏ i, p i ^ e i).factorization q = ∑ i, if p i = q then e i else 0 := by
    rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
    exact Finset.sum_congr rfl fun i _ => by rw [(hp i).factorization_pow, Finsupp.single_apply]
  obtain ⟨r, hr⟩ := h
  rw [← hfac, hr, ← sq, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, two_mul]
  exact ⟨_, rfl⟩

omit [Fintype I] in
/-- Additive version of splitting a dependent product at one index. -/
def splitAt [DecidableEq I] (A : I → Type*) [∀ i, AddCommGroup (A i)] (i : I) :
    ((j : I) → A j) ≃+ A i × ((j : {j // j ≠ i}) → A j) where
  toEquiv := Equiv.piSplitAt i A
  map_add' _ _ := rfl

theorem sum_split [DecidableEq I] (i : I) (f : I → ℕ) :
    ∑ j, f j = f i + ∑ j : {j // j ≠ i}, f j := by
  rw [Fintype.sum_eq_add_sum_compl i]
  exact congr_arg (f i + ·) (Finset.sum_subtype _ (fun j => by simp) f)

private theorem primeFamily_aux (n : ℕ) :
    ∀ (I : Type) [Fintype I] (p e : I → ℕ), (∀ i, (p i).Prime) →
      (∀ q, Even (∑ i, if p i = q then e i else 0)) → Fintype.card I = n →
      Nonempty (Marked ((i : I) → ZMod (p i ^ e i))) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ p e hp htotal hI
    cases isEmpty_or_nonempty I with
    | inl h =>
      letI := h
      exact ⟨Marked.trivial _⟩
    | inr h =>
      obtain ⟨i⟩ := h
      let T := {j : I // j ≠ i}
      let p' : T → ℕ := fun j => p j
      let e' : T → ℕ := fun j => e j
      have hT : Fintype.card T < n := by
        rw [← hI]
        exact Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (not_not.mpr rfl)
      have hrest (q : ℕ) :
          Even ((if p i = q then e i else 0) + ∑ j : T, if p' j = q then e' j else 0) := by
        have hh := htotal q
        rw [sum_split i] at hh
        exact hh
      letI : ∀ i : I, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
      letI : ∀ j : T, NeZero (p' j ^ e' j) := fun j => ⟨pow_ne_zero _ (hp j).ne_zero⟩
      let split := splitAt (fun j => ZMod (p j ^ e j)) i
      by_cases hi : Even (e i)
      · have hpar (q : ℕ) : Even (∑ j : T, if p' j = q then e' j else 0) := by
          apply (Nat.even_add.mp (hrest q)).mp
          split
          · exact hi
          · exact ⟨0, rfl⟩
        obtain ⟨X⟩ := even_exponent (hp i) hi
        obtain ⟨Y⟩ := ih _ hT T p' e' (fun j => hp j) hpar rfl
        exact ⟨(X.prod Y).pull split⟩
      · have hmate : ∃ j : T, p' j = p i ∧ ¬Even (e' j) := by
          by_contra! hn
          have he : Even (∑ j : T, if p' j = p i then e' j else 0) := by
            rw [even_iff_two_dvd]
            apply Finset.dvd_sum
            intro j _
            split
            · next h => exact even_iff_two_dvd.mp (hn j h)
            · exact dvd_zero _
          have hq := hrest (p i)
          rw [if_pos rfl, Nat.even_add] at hq
          exact hi (hq.mpr he)
        obtain ⟨j, hpj, hj⟩ := hmate
        let U := {k : T // k ≠ j}
        let p'' : U → ℕ := fun k => p' k
        let e'' : U → ℕ := fun k => e' k
        have hU : Fintype.card U < n :=
          lt_trans (Fintype.card_subtype_lt (p := fun k => k ≠ j) (x := j) (not_not.mpr rfl)) hT
        have hpar (q : ℕ) : Even (∑ k : U, if p'' k = q then e'' k else 0) := by
          have hh := hrest q
          rw [sum_split j, ← add_assoc, Nat.even_add] at hh
          apply hh.mp
          rw [hpj]
          split
          · rw [Nat.even_add]
            exact iff_of_false hi hj
          · simp
        letI : ∀ k : U, NeZero (p'' k ^ e'' k) :=
          fun k => ⟨pow_ne_zero _ (hp k.val.val).ne_zero⟩
        obtain ⟨X⟩ := odd_exponents (hp i) hpj (Nat.not_even_iff_odd.mp hi)
          (Nat.not_even_iff_odd.mp hj)
        obtain ⟨Y⟩ := ih _ hU U p'' e'' (fun k => hp k.val.val) hpar rfl
        let split' := splitAt (fun k => ZMod (p' k ^ e' k)) j
        exact ⟨(X.prod Y).pull
          ((split.trans ((AddEquiv.refl _).prodCongr split')).trans AddEquiv.prodAssoc.symm)⟩

theorem primeFamily (p e : I → ℕ) (hp : ∀ i, (p i).Prime)
    (h : IsSquare (∏ i, p i ^ e i)) : Nonempty (Marked ((i : I) → ZMod (p i ^ e i))) :=
  primeFamily_aux _ I p e hp (total_even p e hp h) rfl

end SquareOrder

/-- Every finite abelian group of square order admits a perfect symmetric
rational-circle pairing with a specified self-annihilating subgroup. -/
theorem square_order_suffices (G : Type*) [AddCommGroup G] [Finite G]
    (h : IsSquare (Nat.card G)) : Nonempty (Marked G) := by
  obtain ⟨I, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let E := f.trans (DirectSum.addEquivProd _)
  letI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hc : Nat.card G = ∏ i, p i ^ e i := by
    rw [Nat.card_congr E.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hc] at h
  obtain ⟨X⟩ := SquareOrder.primeFamily p e hp h
  exact ⟨X.pull E⟩

/-- Algebraic square-order criterion for the realization corollary. -/
theorem marked_iff_square_order (G : Type*) [AddCommGroup G] [Finite G] :
    Nonempty (Marked G) ↔ IsSquare (Nat.card G) := by
  constructor
  · rintro ⟨X⟩
    exact ⟨Nat.card X.H, X.card.trans (sq _)⟩
  · exact square_order_suffices G

end
end TorsionRealization
