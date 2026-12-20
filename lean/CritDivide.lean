import CritSplitProduct

/-!
# Dividing Smith coordinates

For `L = ⨁ Z/sᵢ`, if the order of `L/dL` reaches the elementary
upper bound then every nonunit factor is divisible by `d`. The subgroup
of multiples of `d` has the divided invariant factors.
-/

noncomputable section
namespace Critical
open Module Submodule Finset

variable {n m d : ℕ} {s : Fin n → ℕ}

theorem all_dvd_of_card (hd : 0 < d)
    (he : Nat.card (ModN (Invariants s) d) = d^(n - unitCount s)) :
    ∀ i, s i ≠ 1 → d ∣ s i := by
  let I := univ.filter (fun i => s i ≠ 1)
  have hc : I.card = n - unitCount s := by
    have h := unitCount_add s
    unfold I
    omega
  have hp : (∏ i ∈ I, Nat.gcd d (s i)) = ∏ _i ∈ I, d := by
    rw [prod_const,hc,← he,card_reduction]
    apply prod_subset (subset_univ _)
    intro i _ hi
    have h : s i = 1 := by simpa [I] using hi
    rw [h,Nat.gcd_one_right]
  intro i hi
  apply Nat.gcd_eq_left_iff_dvd.mp
  by_contra h
  exact hp.not_lt (prod_lt_prod
    (fun j _ => Nat.gcd_pos_of_pos_left _ hd) (fun j _ => Nat.gcd_le_left _ hd)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,lt_of_le_of_ne (Nat.gcd_le_left _ hd) h⟩)

/-- Multiples of `d` in a cyclic group when its order is divisible by `d`. -/
theorem multiples_zmod (hd : 0 < d) (hn : d ∣ n) :
    Nonempty (multiples (ZMod n) d ≃ₗ[ℤ] ZMod (n/d)) := by
  let f := (LinearMap.lsmul ℤ (ZMod n) d).comp (Int.castAddHom (ZMod n)).toIntLinearMap
  let q := (Int.castAddHom (ZMod (n/d))).toIntLinearMap
  have hf : LinearMap.range f = multiples (ZMod n) d :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr ZMod.intCast_surjective)
  have he : (n : ℤ) = (d : ℤ) * ((n/d : ℕ) : ℤ) := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' hn]
  have hk : LinearMap.ker f = LinearMap.ker q := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change (d : ℤ) • (x : ZMod n) = 0 ↔ (x : ZMod (n/d)) = 0
    rw [← Int.cast_smul_eq_zsmul (ZMod n),smul_eq_mul,← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd,he,
      Int.mul_dvd_mul_iff_left (Int.ofNat_ne_zero.mpr hd.ne')]
  exact ⟨(LinearEquiv.ofEq _ _ hf.symm).trans (f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective ZMod.intCast_surjective)))⟩

def multiplesPi {ι : Type} (A : ι → Type) [∀ i, AddCommGroup (A i)] (d : ℕ) :
    multiples (∀ i, A i) d ≃ₗ[ℤ] (∀ i, multiples (A i) d) where
  toFun x i := ⟨x.val i, (Submodule.mem_pi.mp (show x.val ∈
    Submodule.pi Set.univ (fun i => multiples (A i) d) from
      (multiples_pi A d) ▸ x.property)) i (Set.mem_univ _)⟩
  invFun x := ⟨fun i => (x i).val,by
    rw [multiples_pi]
    exact Submodule.mem_pi.mpr (fun i _ => (x i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Keep unit entries and divide the others. -/
def divided (d : ℕ) (s : Fin n → ℕ) (i : Fin n) := if s i = 1 then 1 else s i / d

theorem divided_eq (hd : ∀ i, s i ≠ 1 → d ∣ s i) (i : Fin n) (hi : s i ≠ 1) :
    s i = d * divided d s i := by
  rw [divided,if_neg hi,Nat.mul_div_cancel' (hd i hi)]

theorem DivChain.divided (hs : DivChain s) (hd : ∀ i, s i ≠ 1 → d ∣ s i) :
    DivChain (divided d s) := by
  intro i j hij
  by_cases hi : s i = 1
  · rw [Critical.divided,if_pos hi]
    exact one_dvd _
  have hj : s j ≠ 1 := fun he => hi (Nat.dvd_one.mp (he ▸ hs i j hij))
  rw [Critical.divided,if_neg hi,Critical.divided,if_neg hj]
  exact Nat.div_dvd_div (hd i hi) (hs i j hij)

theorem multiples_invariants (hd : 0 < d) (h : ∀ i, s i ≠ 1 → d ∣ s i) :
    Nonempty (multiples (Invariants s) d ≃ₗ[ℤ] Invariants (divided d s)) := by
  refine ⟨(multiplesPi _ _).trans (LinearEquiv.piCongrRight fun i => ?_)⟩
  by_cases hi : s i = 1
  · rw [divided,if_pos hi,hi]
    exact LinearEquiv.ofSubsingleton _ _
  · rw [divided,if_neg hi]
    exact (multiples_zmod hd (h i hi)).some

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {X : A →ₗ[ℤ] B} {Y : B →ₗ[ℤ] A} {t : Fin m → ℕ}

/-- The lower Smith entries are exactly the divided upper entries,
with any necessary padding by leading units. -/
theorem product_divided [Module.Free ℤ B] [Module.Finite ℤ B]
    (hx : ∃ L : B →ₗ[ℤ] A, L.comp X = LinearMap.id) (hy : Function.Surjective Y)
    (hd : 0 < d) (hs : Smith (productMap X Y d) s) (ht : Smith (productMap Y X d) t)
    (hu : unitCount s = m) :
    (∀ i, s i ≠ 1 → d ∣ s i) ∧ Nonempty (Invariants (divided d s) ≃ₗ[ℤ] Invariants t) := by
  have hcard := product_mod_card hx hy d
  rw [hs.diagonal.rank,ht.diagonal.rank,Nat.card_congr (modEquiv hs.cokernel.some d).toEquiv,
    ← hu] at hcard
  have h := all_dvd_of_card hd hcard
  exact ⟨h,⟨(multiples_invariants hd h).some.symm.trans
    ((multiplesEquiv hs.cokernel.some d).symm.trans
      ((product_multiples hx hy hd).some.symm.trans ht.cokernel.some))⟩⟩

end Critical
