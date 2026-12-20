import TowerFixedClasses
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# Averaging fixed points on a regular block

For an ambient permutation action, a regular block is a set B and an action
of a finite group H supported on B. The formula for the sum of fixed counts
counts pairs (h,x) with hg·x=x. A translate of g centralizing a nonidentity
element of H rules out the case of one fixed point for every h.
-/

namespace Critical.Gaetz
open scoped Classical

variable {H K X : Type} [Group H] [Fintype H] [Group K] [MulAction K X]

noncomputable def fixedIn (B : Set X) (g : K) : ℕ :=
  Nat.card {x : B // g • (x : X) = (x : X)}

theorem fixedIn_le [Finite X] (B : Set X) (g : K) : fixedIn B g ≤ Nat.card B :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem fixedIn_full [Finite X] (B : Set X) (g : K) :
    fixedIn B g = Nat.card B ↔ ∀ x ∈ B, g • x = x := by
  let F : {x : B // g • (x : X) = (x : X)} → B := Subtype.val
  constructor
  · intro h x hx
    obtain ⟨z,hz⟩ := ((Nat.bijective_iff_injective_and_card F).mpr
      ⟨Subtype.val_injective,h⟩).surjective ⟨x,hx⟩
    exact (show ∀ y : B, F z = y → g • (y : X) = (y : X) from
      fun _ e => e ▸ z.property) _ hz
  · intro h
    exact ((Nat.bijective_iff_injective_and_card F).mp
      ⟨Subtype.val_injective,fun x => ⟨⟨x,h x x.property⟩,rfl⟩⟩).2

theorem fixedIn_add_compl [Finite X] (B : Set X) (g : K) :
    fixedIn B g + fixedIn Bᶜ g = Nat.card {x : X // g • x = x} := by
  have e (S : Set X) : fixedIn S g = Nat.card {x : {x : X // g • x = x} // x.val ∈ S} :=
    Nat.card_congr ⟨fun z => ⟨⟨z.val,z.property⟩,z.val.property⟩,
      fun z => ⟨⟨z.val,z.property⟩,z.val.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [e B,e Bᶜ,← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl fun x : {x : X // g • x = x} => x.val ∈ B)

/-- Congruent total counts and agreement outside the block imply
congruent inside counts. -/
theorem fixedIn_modEq [Finite X] {B : Set X} {g k : K} {r : ℕ}
    (he : Nat.card {x : X // g • x = x} ≡ Nat.card {x : X // k • x = x} [MOD r])
    (hout : ∀ x ∉ B, g • x = k • x) :
    fixedIn B g ≡ fixedIn B k [MOD r] := by
  have ho : fixedIn Bᶜ g = fixedIn Bᶜ k := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun x => by rw [hout x x.property]
  rw [← fixedIn_add_compl B g,← fixedIn_add_compl B k,ho] at he
  exact Nat.ModEq.add_right_cancel' _ he

/-- The nonidentity elements of H move precisely the points of B. -/
structure RegularBlock (f : H →* K) (B : Set X) : Prop where
  card : Nat.card B = Fintype.card H
  support : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ x ∈ B

namespace RegularBlock
variable {B : Set X} {f : H →* K} (h : RegularBlock f B)

include h

theorem supported (a : H) {x : X} (hx : x ∉ B) : f a • x = x := by
  by_cases ha : a = 1
  · simp [ha]
  exact not_not.mp fun e => hx ((h.support a ha x).mp e)

theorem maps (a : H) {x : X} (hx : x ∈ B) : f a • x ∈ B := by
  by_contra e
  apply e
  rw [show f a • x = x from MulAction.injective (f a) (h.supported a e)]
  exact hx

variable [Finite X]

theorem regular {x y : X} (hx : x ∈ B) (hy : y ∈ B) : ∃! a : H, f a • x = y := by
  let pr (z : X) := z ∈ B
  have e (z) : pr z = True ↔ z ∈ B := by simp [pr]
  exact block_regular f pr True (fun a ha z => (h.support a ha z).trans (e z).symm)
    ((Nat.card_congr (Equiv.subtypeEquivRight e)).trans h.card) x ((e x).mpr hx) y ((e y).mpr hy)

/-- The ambient subgroup supported on B equals the image of H. If a supported
permutation fixes one point there, its fixed count on B is a positive multiple
of the block size, so it fixes the entire set. -/
theorem full_supported
    (hfaith : Function.Injective (MulAction.toPermHom K X))
    (hcounts : ∀ g k : K, Nat.card {x : X // g • x = x} ≡
      Nat.card {x : X // k • x = x} [MOD Fintype.card H]) :
    f.range = fixingSubgroup K Bᶜ := by
  ext g
  rw [mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨a,rfl⟩ x hx
    exact h.supported a hx
  · intro hg
    have hpos : 0 < Nat.card B := h.card.symm ▸ Fintype.card_pos
    obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hy : g • x ∈ B := by
      by_contra hn
      apply hn
      rw [show g • x = x from MulAction.injective g (hg _ hn)]
      exact hx
    obtain ⟨a,ha,_⟩ := h.regular hx hy
    let k := (f a)⁻¹*g
    have hout (y : X) (hy : y ∉ B) : k • y = y := by
      unfold k
      rw [mul_smul, hg y hy, inv_smul_eq_iff, h.supported a hy]
    have hin : 0 < fixedIn B k := by
      apply Nat.card_pos_iff.mpr
      exact ⟨⟨⟨⟨x,hx⟩,by simp [k,mul_smul,← ha]⟩⟩,inferInstance⟩
    have hmod := fixedIn_modEq (B := B) (hcounts k 1)
      (fun y hny => (hout y hny).trans (one_smul K y).symm)
    rw [(fixedIn_full B 1).mpr (fun y _ => one_smul _ _),h.card] at hmod
    have hd := Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have he : fixedIn B k = Nat.card B :=
      le_antisymm (fixedIn_le _ _) (h.card.trans_le (Nat.le_of_dvd hin hd))
    refine ⟨a,inv_mul_eq_one.mp (hfaith (Equiv.ext fun y => ?_))⟩
    change k • y = (1 : K) • y
    rw [one_smul]
    exact if hy : y ∈ B then (fixedIn_full _ _).mp he y hy else hout y hy

/-- Exactly one h satisfies hg·x=x for each x in the block. -/
theorem sum_fixed {g : K} (hg : ∀ x : X, g • x ∈ B ↔ x ∈ B) :
    ∑ a : H, fixedIn B (f a*g) = Fintype.card H := by
  let P (a : H) (x : B) := (f a*g) • (x : X) = (x : X)
  let pairs := Σ a : H, {x : B // P a x}
  let point (t : pairs) : B := t.2.val
  have hu (x : B) : ∃! a : H, P a x := by
    simpa only [P,mul_smul] using h.regular ((hg x).mpr x.property) x.property
  have bij : Function.Bijective point := by
    constructor
    · rintro ⟨a,⟨x,hx⟩⟩ ⟨b,⟨y,hy⟩⟩ he
      change x = y at he
      subst y
      obtain rfl := (hu x).unique hx hy
      rfl
    · intro x
      obtain ⟨a,ha,_⟩ := hu x
      exact ⟨⟨a,⟨x,ha⟩⟩,rfl⟩
  have e := (Nat.card_congr (Equiv.ofBijective point bij)).trans h.card
  unfold pairs at e
  rw [Nat.card_sigma] at e
  exact e

omit [Finite X] in
/-- No fusion turns conjugation by the setwise stabilizer into an inner
conjugation on each individual element of the supported subgroup. -/
theorem centralizing_translate
    (hfull : f.range = fixingSubgroup K Bᶜ)
    (hnf : ∀ a b, IsConj (f a) (f b) → IsConj a b)
    {g : K} (hg : ∀ x : X, g • x ∈ B ↔ x ∈ B) (a : H) :
    ∃ u : H, Commute (f u*g) (f a) := by
  have hm : g*f a*g⁻¹ ∈ f.range := by
    rw [hfull,mem_fixingSubgroup_iff]
    intro x hx
    have ho : g⁻¹ • x ∉ B := fun e => hx (by simpa using (hg _).mpr e)
    rw [mul_smul,mul_smul,h.supported a ho,smul_inv_smul]
  obtain ⟨b,hb⟩ := hm
  obtain ⟨u,hu⟩ := isConj_iff.mp (hnf b a (isConj_iff.mpr ⟨g,hb.symm⟩).symm)
  refine ⟨u,mul_inv_eq_iff_eq_mul.mp ?_⟩
  calc
    _ = f u * (g*f a*g⁻¹) * (f u)⁻¹ := by rw [mul_inv_rev]; simp only [mul_assoc]
    _ = f a := by rw [← hb,← map_inv,← map_mul,← map_mul,hu]

omit [Finite X] in
/-- A permutation commuting with a free translation cannot have a unique
fixed point on the block. The translation would move that point to another. -/
theorem centralizer_fixed_ne_one {a : H} (ha : a ≠ 1)
    {k : K} (hk : Commute k (f a)) : fixedIn B k ≠ 1 := by
  intro he
  obtain ⟨hs,⟨x⟩⟩ := Nat.card_eq_one_iff_unique.mp he
  have hfix : k • (f a • (x.val : X)) = f a • (x.val : X) := by
    rw [← mul_smul,hk.eq,mul_smul,x.property]
  let y : {z : B // k • (z : X) = (z : X)} := ⟨⟨_,h.maps a x.val.property⟩,hfix⟩
  exact (h.support a ha _).mpr x.val.property
    (congrArg (fun z => z.val.val) (hs.elim y x))

/-- All translates agree off the block and thus have congruent counts on it. -/
theorem translates_modEq
    (hcounts : ∀ g k : K, Nat.card {x : X // g • x = x} ≡
      Nat.card {x : X // k • x = x} [MOD Fintype.card H])
    {g : K} (hg : ∀ x : X, g • x ∈ B ↔ x ∈ B) (a b : H) :
    fixedIn B (f a*g) ≡ fixedIn B (f b*g) [MOD Fintype.card H] := by
  apply fixedIn_modEq (hcounts _ _)
  intro x hx
  have hn := mt (hg x).mp hx
  rw [mul_smul,mul_smul,h.supported a hn,h.supported b hn]

omit h [Finite X] in
theorem full_count_of_mean (m : H → ℕ)
    (hb : ∀ a, m a ≤ Fintype.card H)
    (hmod : ∀ a b, m a ≡ m b [MOD Fintype.card H])
    (hs : ∑ a, m a = Fintype.card H) {u : H} (hu : m u ≠ 1) :
    ∃ a, m a = Fintype.card H := by
  by_contra! hn
  have hlt (a) := lt_of_le_of_ne (hb a) (hn a)
  have eq (a) := (hmod a u).eq_of_lt_of_lt (hlt a) (hlt u)
  have hs' : (∑ _a : H, m u) = Fintype.card H :=
    (Finset.sum_congr rfl (fun a _ => (eq a).symm)).trans hs
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hs'
  exact hu (Nat.eq_of_mul_eq_mul_left Fintype.card_pos (hs'.trans (mul_one _).symm))

/-- The stabilizer induces only left translations on a regular block. -/
theorem stabilizer_acts
    (hsize : 2 ≤ Fintype.card H)
    (hfull : f.range = fixingSubgroup K Bᶜ)
    (hnf : ∀ a b, IsConj (f a) (f b) → IsConj a b)
    (hcounts : ∀ g k : K, Nat.card {x : X // g • x = x} ≡
      Nat.card {x : X // k • x = x} [MOD Fintype.card H])
    {g : K} (hg : ∀ x : X, g • x ∈ B ↔ x ∈ B) :
    ∃ a : H, ∀ x ∈ B, g • x = f a • x := by
  obtain ⟨a,ha⟩ := Fintype.exists_ne_of_one_lt_card hsize (1 : H)
  obtain ⟨u,hu⟩ := h.centralizing_translate hfull hnf hg a
  obtain ⟨v,hv⟩ := full_count_of_mean (fun b => fixedIn B (f b*g))
    (fun b => (fixedIn_le _ _).trans_eq h.card) (h.translates_modEq hcounts hg)
    (h.sum_fixed hg) (h.centralizer_fixed_ne_one ha hu)
  have hfix := (fixedIn_full B (f v*g)).mp (hv.trans h.card.symm)
  refine ⟨v⁻¹,fun x hx => ?_⟩
  rw [map_inv,eq_inv_smul_iff,← mul_smul]
  exact hfix x hx

end RegularBlock
end Critical.Gaetz
