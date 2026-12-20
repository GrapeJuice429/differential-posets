import TowerFixedTransport
import TowerGraphEstimates

/-!
# Wreath actions at every sufficiently high rank

This is the fixed-point and centralizer proof of the high-rank step in
Section 9. The resulting isomorphism identifies the entire permutation
action on the cosets, and in particular its fixed-point character.
-/
namespace Critical.Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

/-- At a rank where all components have size r, the cosets admit equivariant
coordinates for the standard wreath action. -/
theorem tower_wreath_coordinates (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r) {n : ℕ}
    (hb : ∀ c : (suppGraph (i n) r).ConnectedComponent, Nat.card c.supp = r) :
    ∃ (e : G (n+1) ≃* Wreath (G 1) (n+1)) (E : Fin (n+1) × G 1 ≃ Cosets (i n)),
      ∀ g p, g • E p = E (coordinatePerm (e g) p) := by
  classical
  let S := suppGraph (i n) r
  letI : Fintype S.ConnectedComponent := Fintype.ofFinite _
  have card : Fintype.card S.ConnectedComponent = n+1 := by
    have e := Nat.card_congr (Equiv.sigmaFiberEquiv S.connectedComponentMk)
    rw [Nat.card_sigma,index_eq hi ht] at e
    change (∑ c : S.ConnectedComponent, Nat.card c.supp) = _ at e
    simp only [hb,Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
    exact Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) ((mul_comm _ _).trans e)
  let names : Fin (n+1) ≃ S.ConnectedComponent := (Fintype.equivFinOfCardEq card).symm
  let c := names 0
  obtain ⟨t,reg,_,hstab⟩ := tower_regular_block h0 hi ht hr hb c
  obtain ⟨E,_,hw⟩ := reg.coordinates hstab S.connectedComponentMk names (onBlocks (i n) r)
    (fun _ _ => rfl) (fun d => transport_components c d)
  have hc : Fintype.card (G 1) = r := by simpa using tower_order h0 hi ht 1
  obtain ⟨e,he⟩ := wreath_of_coordinates E hw (coset_faithful h0 hi ht n)
    (by rw [Nat.card_eq_fintype_card,tower_order h0 hi ht,hc])
  exact ⟨e,E,he⟩

theorem tower_fixed_wreath (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r) {n : ℕ}
    (hb : ∀ c : (suppGraph (i n) r).ConnectedComponent, Nat.card c.supp = r) :
    ∃ e : G (n+1) ≃* Wreath (G 1) (n+1),
      ∀ x, fixed (i n) x = Nat.card {p : Fin (n+1) × G 1 // coordinatePerm (e x) p = p} := by
  obtain ⟨e,E,he⟩ := tower_wreath_coordinates h0 hi ht hr hb
  refine ⟨e,fun x => Eq.symm (Nat.card_congr (Equiv.subtypeEquiv E fun p => ?_))⟩
  rw [he, E.injective.eq_iff]

/-- The high-rank input to descent, obtained before identifying any tower
inclusion with a standard wreath inclusion. -/
theorem eventually_fixed_wreath (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r) :
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n+1 → ∃ e : G (n+1) ≃* Wreath (G 1) (n+1),
      ∀ x, fixed (i n) x = Nat.card {p : Fin (n+1) × G 1 // coordinatePerm (e x) p = p} := by
  obtain ⟨L,hL⟩ := eventually_components h0 hi ht hr
  refine ⟨max 2 L,fun n hn => tower_fixed_wreath h0 hi ht hr ?_⟩
  cases n with
  | zero => omega
  | succ n => exact hL n (by omega)

end Critical.Gaetz
