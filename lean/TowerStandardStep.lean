import TowerPivot
import TowerUyarColors

/-!
# Normalizing one standard inclusion

Conjugation moves the exceptional label to the final coordinate. Its
pointwise stabilizer is the image of the standard inclusion. This step
retains the fixed-point character needed to continue the descent.
-/

noncomputable section
namespace Critical.Descent
open Gaetz Finset
open scoped Classical
variable {H : Type} [Group H] {m : ℕ}

theorem std_fixes (w : Wreath H m) :
    fixes (stdIncl H m w) (Fin.last m) := by
  simp [fixes,stdIncl,baseIncl,permIncl,extendPerm]

theorem std_old (w : Wreath H m) (i : Fin m) :
    fixes (stdIncl H m w) i.castSucc ↔ fixes w i := by
  simp [fixes,stdIncl,baseIncl,permIncl,extendPerm]

theorem fixes_last_iff (w : Wreath H (m+1)) :
    fixes w (Fin.last m) ↔ w ∈ (stdIncl H m).range := by
  constructor
  · rintro ⟨hp,hl⟩
    obtain ⟨p, he⟩ := permIncl_range m w.right hp
    refine ⟨⟨fun i => w.left i.castSucc,p⟩,SemidirectProduct.ext ?_ he⟩
    funext i
    exact Fin.lastCases (by simp [stdIncl,baseIncl,hl]) (fun i => by simp [stdIncl,baseIncl]) i
  · rintro ⟨w,rfl⟩
    exact std_fixes w

variable [Fintype H]

theorem support_std (w : Wreath H m) : supportCount (stdIncl H m w) = supportCount w := by
  rw [support_eq,support_eq]
  congr 1
  let a := fun j : Fin m => ¬ fixes w j
  let b := fun j : Fin (m+1) => ¬ fixes (stdIncl H m w) j
  let f : {i // a i} → {j // b j} := fun i =>
    ⟨i.val.castSucc,fun h => i.property ((std_old w _).mp h)⟩
  apply Nat.card_congr
  symm
  apply Equiv.ofBijective f
  constructor
  · intro x y e
    exact Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val e))
  · rintro ⟨j,hj⟩
    revert hj
    refine Fin.lastCases ?_ ?_ j
    · intro h
      exact (h (std_fixes _)).elim
    · intro i hi
      exact ⟨⟨i,fun h => hi ((std_old _ _).mpr h)⟩,rfl⟩

theorem fixed_std (w : Wreath H m) :
    fixedCount (stdIncl H m w) = fixedCount w + Fintype.card H := by
  have h := support_add_fixed (stdIncl H m w)
  rw [support_std,Nat.succ_mul,← support_add_fixed w,add_assoc] at h
  exact Nat.add_left_cancel h

/-- Order equality upgrades the inclusion into the pointwise stabilizer
to a compatible isomorphism of the lower group with a wreath product. -/
theorem lower_iso {A : Type} [Group A] [Finite A]
    (f : A →* Wreath H (m+1)) (hf : Function.Injective f)
    (hc : Nat.card A = Nat.card (Wreath H m)) (hp : ∀ a, fixes (f a) (Fin.last m)) :
    ∃ e : A ≃* Wreath H m, ∀ a, f a = stdIncl H m (e a) := by
  let g := stdIncl H m
  let eg : Wreath H m ≃* g.range := MonoidHom.ofInjective (stdIncl_injective H m)
  let v : A →* g.range := f.codRestrict g.range (fun x => (fixes_last_iff _).mp (hp x))
  have hinj : Function.Injective v := fun _ _ h => hf (congrArg Subtype.val h)
  letI : Finite (Wreath H m) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  letI : Finite g.range := Finite.of_equiv _ eg.toEquiv
  have hb : Function.Bijective v :=
    (Nat.bijective_iff_injective_and_card v).mpr ⟨hinj,hc.trans (Nat.card_congr eg.toEquiv)⟩
  refine ⟨(MulEquiv.ofBijective v hb).trans eg.symm,fun a => ?_⟩
  exact congrArg Subtype.val (eg.apply_symm_apply (v a)).symm

end Critical.Descent
