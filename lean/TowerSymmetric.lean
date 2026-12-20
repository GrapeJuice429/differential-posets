import TowerUyarGraph

/-!
# Symmetric groups and the parameter-one case of §9

The subgroup calculation only needs two consequences of the natural
coset character. At the identity it gives the order of the subgroup.
On the subgroup it is positive, so Burnside's average is strictly
greater than one. Restricting to one orbit and its complement then
forces a singleton by the factorial inequality.

For the tower, the coset action and the coordinate action are both
full symmetric groups. Relabeling the underlying sets compares their
fixed counts, including in degree six.
-/

namespace Critical.Gaetz
open Equiv MulAction
open scoped Classical

theorem factorial_split_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a.factorial * b.factorial < (a + b - 1).factorial := by
  induction a, ha using Nat.le_induction with
  | base =>
    rw [show 2 + b - 1 = b + 1 by omega, Nat.factorial_succ b]
    exact Nat.mul_lt_mul_of_pos_right (show 2 < b + 1 by omega) (Nat.factorial_pos b)
  | succ a ha ih =>
    rw [show a + 1 + b - 1 = (a + b - 1) + 1 by omega, Nat.factorial_succ a,
      Nat.factorial_succ (a + b - 1), mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left ih (by omega)).trans_le
      (Nat.mul_le_mul_right _ (by omega))

variable {X : Type} [Fintype X] (H : Subgroup (Perm X))

/-- Restriction to the two parts of an invariant partition is injective. -/
private theorem card_le_split (s : Set X) (hs : ∀ g : H, ∀ x, g.val x ∈ s ↔ x ∈ s) :
    Nat.card H ≤ (Nat.card s).factorial * (Nat.card (sᶜ : Set X)).factorial := by
  let f (g : H) : Perm s × Perm (sᶜ : Set X) :=
    (g.val.subtypePerm (hs g), g.val.subtypePerm (fun x => not_congr (hs g x)))
  have inj : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ s
    · exact congrArg (fun p => (p.1 ⟨x,hx⟩).val) he
    · exact congrArg (fun p => (p.2 ⟨x,hx⟩).val) he
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm] using
    Nat.card_le_card_of_injective _ inj

private theorem multiple_orbits (hm : 2 ≤ Fintype.card X)
    (hp : ∀ g : H, 0 < Nat.card {x : X // g.val x = x}) :
    1 < Fintype.card (Quotient (orbitRel H X)) := by
  have hpos (g : H) : 1 ≤ Fintype.card (fixedBy X g) := by
    rw [← Nat.card_eq_fintype_card]
    exact hp g
  have hstrict : 1 < Fintype.card (fixedBy X (1 : H)) := by
    simpa [fixedBy_one_eq_univ] using hm
  have hsum : (∑ _ : H, 1) < ∑ g : H, Fintype.card (fixedBy X g) :=
    Finset.sum_lt_sum (fun g _ => hpos g) ⟨1, Finset.mem_univ _, hstrict⟩
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] at hsum
  exact Nat.lt_of_mul_lt_mul_right ((one_mul (Fintype.card H)).trans_lt hsum)

/-- A subgroup of the order of a point stabilizer whose elements each
have a fixed point has a common fixed point. -/
theorem symmetric_common_fixed (hm : 2 ≤ Fintype.card X)
    (ho : Nat.card H = (Fintype.card X - 1).factorial)
    (hp : ∀ g : H, 0 < Nat.card {x : X // g.val x = x}) :
    ∃ x : X, ∀ g : H, g.val x = x := by
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp (multiple_orbits H hm hp)
  let s := orbit H a.out
  have hb : b.out ∉ s := by
    intro hba
    apply hab
    exact a.out_eq.symm.trans ((Quotient.sound (orbitRel_apply.mpr hba)).symm.trans b.out_eq)
  have hs (g : H) (x : X) : g.val x ∈ s ↔ x ∈ s := by
    change g • x ∈ orbit H a.out ↔ x ∈ orbit H a.out
    rw [← orbit_eq_iff, ← orbit_eq_iff, orbit_smul]
  have ha' : 0 < Nat.card s := (Set.ncard_pos s.toFinite).mpr ⟨a.out, mem_orbit_self _⟩
  have hb' : 0 < Nat.card (sᶜ : Set X) := (Set.ncard_pos (sᶜ : Set X).toFinite).mpr ⟨b.out, hb⟩
  have total : Nat.card s + Nat.card (sᶜ : Set X) = Fintype.card X :=
    (Set.ncard_add_ncard_compl s).trans Nat.card_eq_fintype_card
  have small : Nat.card s = 1 ∨ Nat.card (sᶜ : Set X) = 1 := by
    by_contra! hh
    have bound := card_le_split H s hs
    rw [ho, ← total] at bound
    exact (factorial_split_lt (a := Nat.card s) (b := Nat.card (sᶜ : Set X))
      (by omega) (by omega)).not_ge bound
  rcases small with h | h
  · obtain ⟨x,hx⟩ := Nat.card_eq_one_iff_exists.mp h
    exact ⟨x, fun g => congrArg Subtype.val (hx ⟨_, (hs g _).mpr x.property⟩)⟩
  · obtain ⟨x,hx⟩ := Nat.card_eq_one_iff_exists.mp h
    exact ⟨x, fun g => congrArg Subtype.val (hx ⟨_, (not_congr (hs g _)).mpr x.property⟩)⟩

private theorem pred_factorial_of_mul {m k : ℕ} (hm : 2 ≤ m) (h : m * k = m.factorial) :
    k = (m - 1).factorial := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m by omega)
  rw [h]
  simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using Nat.factorial_succ (m - 1)

variable (hm : 2 ≤ Fintype.card X)
    (h : ∀ g, fixed H.subtype g = Nat.card {x : X // g x = x})

include h in
private theorem fixed_on_subgroup (g : H) : 0 < Nat.card {x : X // g.val x = x} := by
  rw [← h, fixed_pos_iff]
  exact ⟨1, g, by simp⟩

include hm h in
theorem symmetric_subgroup_order :
    Nat.card H = (Fintype.card X - 1).factorial := by
  have hc := card_mul_cosets H.subtype H.subtype_injective
  rw [← fixed_one, h, Fintype.card_perm] at hc
  rw [Nat.card_eq_fintype_card]
  apply pred_factorial_of_mul hm
  simpa only [Perm.one_apply, Nat.card_eq_fintype_card, Fintype.card_subtype_true] using hc

include hm h in
/-- The natural coset character determines a point stabilizer. -/
theorem symmetric_subgroup :
    ∃ x : X, H = stabilizer (Perm X) x := by
  have ho := symmetric_subgroup_order H hm h
  obtain ⟨x,hx⟩ := symmetric_common_fixed H hm ho (fixed_on_subgroup H h)
  refine ⟨x, Subgroup.eq_of_le_of_card_ge (fun g hg => mem_stabilizer_iff.mpr (hx ⟨g,hg⟩)) ?_⟩
  rw [ho, Nat.card_eq_fintype_card]
  apply le_of_eq
  apply pred_factorial_of_mul hm
  simpa [orbit_eq_univ, Fintype.card_perm] using
    card_orbit_mul_card_stabilizer_eq_card_group (Perm X) x

include hm h in
/-- The two orbits are a fixed point and its complement. -/
theorem symmetric_two_orbits :
    Nat.card (Quotient (orbitRel H X)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ (multiple_orbits H hm (fixed_on_subgroup H h))
  obtain ⟨x,hx⟩ := symmetric_subgroup H hm h
  let f (q : Quotient (orbitRel H X)) := decide (q.out = x)
  have inj : Function.Injective f := by
    intro a b he
    have hsame : a.out = x ↔ b.out = x := by simpa [f] using he
    apply a.out_eq.symm.trans
    refine Eq.trans (Quotient.sound (orbitRel_apply.mpr ?_)) b.out_eq
    by_cases ha : a.out = x
    · rw [ha, hsame.mp ha]
      exact mem_orbit_self _
    · have hb := mt hsame.mpr ha
      have hs : Equiv.swap b.out a.out ∈ H :=
        hx.ge (mem_stabilizer_iff.mpr (swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm ha)))
      exact mem_orbit_iff.mpr ⟨⟨_,hs⟩, swap_apply_left _ _⟩
  simpa using Fintype.card_le_of_injective f inj

include hm in
/-- The image form also applies to a homomorphism with a nontrivial kernel. -/
theorem symmetric_range_iff {A : Type} [Group A] (j : A →* Perm X) :
    (∀ g, fixed j g = Nat.card {x : X // g x = x}) ↔
      ∃ x : X, j.range = stabilizer (Perm X) x := by
  constructor
  · intro hj
    apply symmetric_subgroup j.range hm
    intro g
    rw [← hj]
    exact congrArg (fun K : Subgroup (Perm X) => Nat.card {q : Perm X ⧸ K // g • q = q})
      (Subgroup.range_subtype j.range)
  · rintro ⟨x,hx⟩ g
    refine (congrArg (fun K : Subgroup (Perm X) => Nat.card {q : Perm X ⧸ K // g • q = q})
      hx).trans ?_
    have bij : Function.Bijective (ofQuotientStabilizer (Perm X) x) :=
      ⟨injective_ofQuotientStabilizer _ _,
        fun y => ⟨QuotientGroup.mk (swap x y), swap_apply_left _ _⟩⟩
    let d := Equiv.ofBijective _ bij
    refine Nat.card_congr (Equiv.subtypeEquiv d ?_)
    intro q
    rw [← d.injective.eq_iff]
    exact iff_of_eq (congrArg (· = d q) (ofQuotientStabilizer_smul _ _ _ _))

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)}
    (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i 1)

include h0 hi ht

/-- The lower group fixes a block in any coordinate model with the required
coset character. At parameter one each block contains a single point. -/
theorem fixed_pivot_one (n : ℕ) (e : G (n+2) ≃* Wreath (G 1) (n+2))
    (he : ∀ x, fixed (i (n+1)) x =
      Nat.card {p : Fin (n+2) × G 1 // coordinatePerm (e x) p = p}) :
    ∃ j : Fin (n+2), ∀ x : G (n+1), (e (i (n+1) x)).right j = j := by
  have h1 : Fintype.card (G 1) = 1 := by simpa using tower_order h0 hi ht 1
  have hX : Fintype.card (Fin (n+2) × G 1) = n+2 := by simp [h1]
  let f := (coordinateHom (G 1) (n+2)).comp (e.toMonoidHom.comp (i (n+1)))
  have hf : Function.Injective f := coordinate_injective.comp (e.injective.comp (hi _))
  have ho : Nat.card f.range = (Fintype.card (Fin (n+2) × G 1) - 1).factorial := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, hX]
    simp [Nat.card_eq_fintype_card, tower_order h0 hi ht]
  have hp (g : f.range) : 0 < Nat.card {p : Fin (n+2) × G 1 // g.val p = p} := by
    obtain ⟨x,hx⟩ := g.property
    rw [← hx]
    change 0 < Nat.card {p : Fin (n+2) × G 1 // coordinatePerm (e (i (n+1) x)) p = p}
    rw [← he, fixed_succ hi ht]
    exact Nat.succ_pos _
  obtain ⟨p,hp⟩ := symmetric_common_fixed f.range (by omega) ho hp
  exact ⟨p.1, fun x => congrArg Prod.fst (hp ⟨f x, ⟨x, rfl⟩⟩)⟩

/-- Choose the isomorphism using the faithful coset action so that it
intertwines fixed counts with the coordinate action. -/
theorem rank_one_fixed_wreath (n : ℕ) :
    ∃ e : G (n+1) ≃* Wreath (G 1) (n+1),
      ∀ x, fixed (i n) x = Nat.card {p : Fin (n+1) × G 1 // coordinatePerm (e x) p = p} := by
  have h1 : Fintype.card (G 1) = 1 := by simpa using tower_order h0 hi ht 1
  let _ := wreathFintype (G 1) (n+1)
  let _ := Fintype.ofFinite (Cosets (i n))
  have hX : Fintype.card (Cosets (i n)) = n+1 := by
    simpa [Nat.card_eq_fintype_card] using index_eq hi ht n
  let d : Cosets (i n) ≃ Fin (n+1) × G 1 := Fintype.equivOfCardEq (by simp [hX, h1])
  let f := MulAction.toPermHom (G (n+1)) (Cosets (i n))
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨coset_faithful h0 hi ht n, by simp [Fintype.card_perm, hX, tower_order h0 hi ht]⟩
  have hg : Function.Bijective (coordinateHom (G 1) (n+1)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨coordinate_injective, ?_⟩
    rw [← Nat.card_eq_fintype_card, wreath_card]
    simp [Fintype.card_perm, h1]
  let u := (MulEquiv.ofBijective f hf).trans (Equiv.permCongrHom d)
  let v := MulEquiv.ofBijective _ hg
  refine ⟨u.trans v.symm, fun x => Nat.card_congr (Equiv.subtypeEquiv d ?_)⟩
  intro q
  change x • q = q ↔ v (v.symm (u x)) (d q) = d q
  rw [v.apply_symm_apply]
  change x • q = q ↔ d (x • d.symm (d q)) = d q
  rw [d.symm_apply_apply, d.injective.eq_iff]

end Critical.Gaetz
