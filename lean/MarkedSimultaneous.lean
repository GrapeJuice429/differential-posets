import WiringParameters
import MarkedAuxiliary
import MarkedPadding
import MarkedCarries
import TorsionProjections

/-!
# Simultaneous realization of marked pairings

For every finite family there is a single positive modulus. Each positive
multiple admits a common choice of lower ranks. All the resulting orders
are infinite ordinary differential posets. The isometries refer both to
the common labeling of the ranks and to the up matrices of these orders.
-/
namespace TorsionRealization
open Finset Function Matrix Differential
open scoped Classical
noncomputable section
variable {P V I : Type} [Fintype P] [Fintype V]
  {r : ℕ} {S : Stars r P V} {A : I → Type} [∀ i, AddCommGroup (A i)]

/-- All layouts share their first two up maps. Relative to the same
original layout only one star is permuted. The common rank sizes are
defined for all natural ranks. -/
def TogetherMarked (r : ℕ) (X : ∀ i, Marked (A i)) : Prop :=
  ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
    (p : P) (L : Layout S), OnRanks L.sizes L ∧
    ∀ i, ∃ M : Layout S, OneStar p L M ∧ OnRanks L.sizes M ∧
      L.Cᵀ * L.C = M.Cᵀ * M.C ∧ Nonempty (Cok M.Cᵀ ≃+ (X i).H) ∧
      Nonempty (Isometry (gramMarked M.C M.injective) (X i)) ∧ Carries L.sizes M (X i)

/-- The direct product of all selected subgroups. -/
abbrev Marks (X : ∀ i, Marked (A i)) := ∀ i, (X i).H

lemma order_dvd {H J : Type} [AddCommGroup H] {N : ℕ} (h : ∀ x : H, N • x = 0)
    {d : J → ℕ} (e : H ≃+ CyclicProd d) (j : J) : d j ∣ N := by
  let y : CyclicProd d := fun _ => 1
  have k := congrArg (fun z => e z j) (h (e.symm y))
  simp only [map_nsmul,AddEquiv.apply_symm_apply,map_zero,Pi.smul_apply,Pi.zero_apply] at k
  change N • (1 : ZMod (d j)) = 0 at k
  rwa [nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at k

/-- Use the displayed least common multiple of §5.2, with the exponent of
the whole marked subgroup and any auxiliary group satisfying the given
order and binary dimension conditions. -/
theorem simultaneous_modulus (X : ∀ i, Marked (A i)) [Finite I] [∀ i, Finite (A i)]
    (E : Type) [AddCommGroup E] [Fintype E] {k d : ℕ} (hk : 0 < k)
    (two : Direct.Two (Marks X × E) ≃+ Direct.Bits (2*k))
    (mass : AddMonoid.exponent (Marks X) ^ 2 ∣ Fintype.card E)
    (hd : 8 ≤ d) (div : AddMonoid.exponent (Marks X) ∣ d) :
    ∃ B : ℕ, ∀ r : ℕ, B ≤ r →
      Wiring.modulus (Nat.card (Marks X × E)) d (AddMonoid.exponent (Marks X)) ∣ r →
      TogetherMarked r X := by
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite (Marks X)
  let N := AddMonoid.exponent (Marks X)
  have hN : 0 < N := Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite
  have ha := Direct.large_of_binary_dimension hk two
  have ht := Direct.total_if_even_binary_dimension two
  obtain ⟨J,hJ,q,hq,⟨e⟩⟩ := family_coordinates X
  obtain ⟨M,hs,_,encode⟩ := encode_family X q hq e
  have sizes (a : Σ i, J i) : 1 < familyOrder q a := hq a.1 a.2
  have dv (a : Σ i, J i) : familyOrder q a ∣ N :=
    order_dvd (H := Marks X) AddMonoid.exponent_nsmul_eq_zero (familyCoords e) a
  obtain ⟨T,_,R,_,_,_⟩ := prescribe_aux (familyOrder q) sizes (familyCoords e) N hN M hs ha ht mass
  have kill : ∀ a : Marks X, d • a = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp div
  obtain ⟨B,ready⟩ := Wiring.common_labels R d (Wiring.shifted ha two) hd kill
  refine ⟨B,?_⟩
  intro r hr h
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨c,w,hw,hc⟩ := ready r hr h
  refine ⟨c.P,c.V,c.fp,c.fv,c.stars,c.pin,c.original,c.original.on_sizes,?_⟩
  intro i
  obtain ⟨U,hsw,u,hu⟩ := c.select (productProjection (fun j => (X j).H) i)
    (productProjection_surjective _ i)
  have lifts (v : c.V) (j : J i) :
      (w v ⟨i,j⟩ : ZMod (q i j)) = e i (u (cls U.C v)) j := by
    rw [hu]
    exact hw v ⟨i,j⟩
  obtain ⟨f,_⟩ := encode i U.C U.injective u w N dv lifts hc
  exact ⟨U,hsw,hsw.occurs,c.original.same_gram U,⟨u⟩,⟨f⟩,hsw.occurs.carries f⟩

/-- The simultaneous realization theorem, including the empty family
and targets with trivial marked subgroup. Absorb the threshold into
the period so that *every* positive multiple works. -/
theorem simultaneous_marked (X : ∀ i, Marked (A i)) [Finite I] [∀ i, Finite (A i)] :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℕ, 0 < r → L ∣ r → TogetherMarked r X := by
  let N := AddMonoid.exponent (Marks X)
  have hN : 0 < N := Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite
  obtain ⟨E,_,_,k,mass,hk,⟨two⟩⟩ := Direct.choose_auxiliary (Marks X) N hN
  let d := N*8
  have hd : 8 ≤ d := Nat.le_mul_of_pos_left _ hN
  obtain ⟨B,good⟩ := simultaneous_modulus X E hk two mass hd (dvd_mul_right _ _)
  let m := Wiring.modulus (Nat.card (Marks X × E)) d N
  have hm : 0 < m := Wiring.modulus_pos Nat.card_pos (by omega) hN
  refine ⟨m*(B+1),by positivity,?_⟩
  intro r hr dv
  have le : m*(B+1) ≤ r := Nat.le_of_dvd hr dv
  have := Nat.le_mul_of_pos_left (B+1) hm
  exact good r (by omega) ((dvd_mul_right _ _).trans dv)

end
end TorsionRealization
