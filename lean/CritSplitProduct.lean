import CritModBlocks
import CritUnique

/-!
# Two rectangular products

For a split injection `X` and a surjection `Y`, compare the cokernels of
`d-XY` and `d-YX`. The smaller one embeds as the multiples of `d` in the
larger one. Reducing the larger one modulo `d` removes the image of `X`.
No transpose or orthogonality hypothesis is needed.
-/

noncomputable section
namespace Critical
open Module Submodule Finset

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The endomorphism `d I - X Y` on the codomain of `X`. -/
def productMap (X : A →ₗ[ℤ] B) (Y : B →ₗ[ℤ] A) (d : ℕ) : Module.End ℤ B :=
  (d : ℤ) • LinearMap.id - X.comp Y

@[simp] theorem productMap_apply (X : A →ₗ[ℤ] B) (Y : B →ₗ[ℤ] A) (d : ℕ) (y : B) :
    productMap X Y d y = (d : ℤ) • y - X (Y y) := rfl

/-- The quotient map onto a cokernel. -/
abbrev cok (T : Module.End ℤ A) : A →ₗ[ℤ] Coker T := (LinearMap.range T).mkQ

theorem cok_zero (T : Module.End ℤ A) (x : A) : cok T (T x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

variable {X : A →ₗ[ℤ] B} {Y : B →ₗ[ℤ] A} {d : ℕ}

theorem cok_product (X : A →ₗ[ℤ] B) (Y : B →ₗ[ℤ] A) (d : ℕ) (z : B) :
    cok (productMap X Y d) (X (Y z)) = (d : ℤ) • cok (productMap X Y d) z := by
  have h := cok_zero (productMap X Y d) z
  rw [productMap_apply,map_sub,map_smul,sub_eq_zero] at h
  exact h.symm

theorem product_kernel [Module.Free ℤ B] (hx : ∃ L : B →ₗ[ℤ] A, L.comp X = LinearMap.id)
    (Y : B →ₗ[ℤ] A) (hd : 0 < d) :
    LinearMap.ker ((cok (productMap X Y d)).comp X) = LinearMap.range (productMap Y X d) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.comp_apply]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    rw [productMap_apply] at hz
    have hdz : (d : ℤ) • z = X (x + Y z) := by rw [map_add,← hz,sub_add_cancel]
    have hi := split_injective hx
    obtain ⟨L,hL⟩ := hx
    have he : (d : ℤ) • L z = x + Y z := by
      rw [← map_smul,hdz,← LinearMap.comp_apply,hL,LinearMap.id_apply]
    have he' : X (L z) = z := by
      apply (LinearMap.lsmul_injective (M := B) (Int.ofNat_ne_zero.mpr hd.ne'))
      rw [LinearMap.lsmul_apply,LinearMap.lsmul_apply,← map_smul,he,hdz]
    refine ⟨L z,hi ?_⟩
    rw [productMap_apply,map_sub,map_smul,he',hz]
  · rintro ⟨y,rfl⟩
    have he : X (productMap Y X d y) = productMap X Y d (X y) := by
      rw [productMap_apply,map_sub,map_smul,productMap_apply]
    rw [he,cok_zero]

theorem product_range (X : A →ₗ[ℤ] B) (hy : Function.Surjective Y) (d : ℕ) :
    LinearMap.range ((cok (productMap X Y d)).comp X) = multiples (Coker (productMap X Y d)) d := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hy y
    exact ⟨_,(cok_product X Y d z).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (LinearMap.range (productMap X Y d)).mkQ_surjective y
    exact ⟨Y z,cok_product _ _ _ _⟩

theorem product_multiples [Module.Free ℤ B] (hx : ∃ L : B →ₗ[ℤ] A, L.comp X = LinearMap.id)
    (hy : Function.Surjective Y) (hd : 0 < d) :
    Nonempty (Coker (productMap Y X d) ≃ₗ[ℤ] multiples (Coker (productMap X Y d)) d) := by
  let f := (cok (productMap X Y d)).comp X
  exact ⟨(Submodule.quotEquivOfEq _ _ (product_kernel hx Y hd).symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (product_range X hy d)))⟩

theorem product_mod (X : A →ₗ[ℤ] B) (hy : Function.Surjective Y) (d : ℕ) :
    Nonempty (ModN (Coker (productMap X Y d)) d ≃ₗ[ℤ] ModN (Complement X) d) := by
  let T := productMap X Y d
  let q := cok T
  let g := (reduction (Complement X) d).comp (project X)
  apply reduced_presentation q g (LinearMap.range T).mkQ_surjective
    ((reduction_surjective _ _).comp (LinearMap.range X).mkQ_surjective)
  intro x
  rw [show g x = reduction (Complement X) d (project X x) from rfl,reduction_eq_zero]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := (LinearMap.range X).mkQ_surjective z
    change (d : ℤ) • project X z = project X x at hz
    rw [← map_smul] at hz
    obtain ⟨a,ha⟩ := (Submodule.Quotient.eq (LinearMap.range X)).mp hz
    obtain ⟨y,rfl⟩ := hy a
    refine ⟨q (z-y),?_⟩
    have hq : q (X (Y y)) = (d : ℤ) • q y := cok_product _ _ _ _
    rw [map_sub,smul_sub,← hq,ha,map_sub,map_smul,sub_sub_cancel]
  · rintro ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := (LinearMap.range T).mkQ_surjective z
    change q x = (d : ℤ) • q z at hz
    rw [← map_smul] at hz
    obtain ⟨y,hy⟩ := (Submodule.Quotient.eq (LinearMap.range T)).mp hz
    change (d : ℤ) • y - X (Y y) = x - (d : ℤ) • z at hy
    refine ⟨project X (y + z),?_⟩
    rw [← map_smul,smul_add,show x = (d : ℤ) • y - X (Y y) + (d : ℤ) • z from
      sub_eq_iff_eq_add.mp hy.symm,map_add,map_add,map_sub,project_up,sub_zero]

theorem card_mod_free (A : Type) [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A] (d : ℕ) :
    Nat.card (ModN A d) = d ^ finrank ℤ A := by
  rw [Nat.card_congr (modEquiv (finBasis ℤ A).equivFun d).toEquiv,
    Nat.card_congr (modPi (fun _ : Fin (finrank ℤ A) => ℤ) d).toEquiv,Nat.card_pi]
  have h : Nat.card (ModN ℤ d) = d := by
    change Nat.card (ModN (ZMod 0) d) = _
    rw [Nat.card_congr (mod_zmod d 0).some.toEquiv,Nat.card_zmod,Nat.gcd_zero_right]
  simp only [h,prod_const,Finset.card_fin]

theorem product_mod_card [Module.Free ℤ B] [Module.Finite ℤ B]
    (hx : ∃ L : B →ₗ[ℤ] A, L.comp X = LinearMap.id) (hy : Function.Surjective Y) (d : ℕ) :
    Nat.card (ModN (Coker (productMap X Y d)) d) = d ^ (finrank ℤ B - finrank ℤ A) := by
  letI := split_free hx
  rw [Nat.card_congr (product_mod X hy d).some.toEquiv,card_mod_free,
    ← complement_size (split_injective hx),Nat.add_sub_cancel]

end Critical
