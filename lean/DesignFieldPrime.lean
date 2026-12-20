import DesignFieldCore
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.GroupTheory.Coset.Card

/-! # Arbitrarily large fields with a specified number of symmetric colors -/

noncomputable section
namespace TorsionRealization.Design.Palette
open Finset
open scoped Classical

variable {F C : Type} [Field F] [Fintype F] [Fintype C] [Nonempty C]

theorem subgroup (C : Type) [Fintype C] [Nonempty C] {k : ℕ} (hk : 0 < k)
    (hs : Fintype.card F = Fintype.card C * (2*k) + 1) :
    ∃ H : Subgroup Fˣ, Nat.card H = 2*k ∧ (-1 : Fˣ) ∈ H ∧ (1 : F) ≠ -1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,hs,Nat.add_sub_cancel] at hg
  let u := g ^ Fintype.card C
  have hu : orderOf u = 2*k := by
    rw [show u = _ from rfl,orderOf_pow_of_dvd Fintype.card_ne_zero
      (show Fintype.card C ∣ orderOf g by rw [hg]; exact dvd_mul_right _ _),hg,
      Nat.mul_div_cancel_left _ Fintype.card_pos]
  have hne : (↑(u^k) : F) ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one (show u^k = 1 from Units.ext h)
    rw [hu] at hd
    have := Nat.le_of_dvd hk hd
    omega
  have hsq : (↑(u^k) : F)^2 = 1 := by
    rw [pow_two,← Units.val_mul,← pow_two,← pow_mul,mul_comm k,← hu,
      pow_orderOf_eq_one,Units.val_one]
  have hneg := (sq_eq_one_iff.mp hsq).resolve_left hne
  refine ⟨Subgroup.zpowers u,(Nat.card_zpowers u).trans hu,?_,?_⟩
  · have he : u^k = -1 := Units.ext hneg
    rw [← he]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k
  exact fun he => hne (hneg.trans he.symm)

theorem from_size {k : ℕ} (hk : 0 < k)
    (hs : Fintype.card F = Fintype.card C * (2*k) + 1) :
    Nonempty (Palette F C) := by
  obtain ⟨H,hH,hneg,hne⟩ := subgroup C hk hs
  have hq : Fintype.card (Fˣ ⧸ H) = Fintype.card C := by
    have hu := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [hH,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_units,hs,
      Nat.add_sub_cancel] at hu
    exact Nat.mul_right_cancel (by omega : 0 < 2*k) hu.symm
  let e : (Fˣ ⧸ H) ≃ C := Fintype.equivOfCardEq hq
  let χ (x : F) : C := if h : x = 0 then Classical.arbitrary C else
    e (QuotientGroup.mk (Units.mk0 x h))
  let f (u : H) := (u.val : F)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Units.ext h)
  let s := univ.image f
  have hm (x : F) : x ∈ s ↔ ∃ u : Fˣ, u ∈ H ∧ (u : F) = x := by
    simp [s,f]
  refine ⟨⟨s,χ,(hm _).mpr ⟨1,H.one_mem,rfl⟩,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := (hm _).mp hx
    exact u.ne_zero
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := (hm _).mp hx
    exact (hm _).mpr ⟨-1*u,H.mul_mem hneg hu,by simp⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := (hm _).mp hx
    intro he
    apply hne
    apply mul_right_cancel₀ u.ne_zero
    rw [one_mul,neg_one_mul]
    exact he
  · rw [show s.card = 2*k from by
      rw [show s = univ.image f from rfl,card_image_of_injective _ hf,card_univ,
        ← Nat.card_eq_fintype_card,hH],hs]
  intro x y hx hy
  simp only [χ,dif_neg hx,dif_neg hy,e.injective.eq_iff,QuotientGroup.eq_iff_div_mem]
  constructor
  · intro h
    refine ⟨x/y,(hm _).mpr ⟨_,h,?_⟩,(div_mul_cancel₀ _ hy).symm⟩
    rw [Units.val_div_eq_div_val,Units.val_mk0,Units.val_mk0]
  rintro ⟨a,ha,he⟩
  obtain ⟨u,hu,rfl⟩ := (hm _).mp ha
  have he' : Units.mk0 x hx / Units.mk0 y hy = u := by
    apply Units.ext
    rw [Units.val_div_eq_div_val,Units.val_mk0,Units.val_mk0,div_eq_iff hy]
    exact he
  rwa [he']

/-- A prime field of any required size lower bound, with order one modulo
the requested integer and all specified difference colors. -/
theorem available (C : Type) [Fintype C] [Nonempty C] (M : ℕ) (hM : 0 < M) (B : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Palette F C),
      B < Fintype.card F ∧ M ∣ Fintype.card F - 1 := by
  let J := Fintype.card C
  have hJ : 0 < J := Fintype.card_pos
  obtain ⟨p,hp,hb,hm⟩ := Nat.exists_prime_gt_modEq_one (k := J*(2*M)) (B+1)
    (by positivity)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hm.symm
  have hpos : 0 < M*a := by
    have : 0 < a := by
      by_contra! hh
      rw [show a = 0 from by omega,mul_zero] at ha
      omega
    exact Nat.mul_pos hM this
  have hs : Fintype.card (ZMod p) = Fintype.card C * (2*(M*a)) + 1 := by
    rw [ZMod.card,← mul_assoc 2,← mul_assoc,← ha,Nat.sub_add_cancel hp.one_lt.le]
  obtain ⟨P⟩ := from_size hpos hs
  refine ⟨ZMod p,inferInstance,inferInstance,P,by rw [ZMod.card]; omega,?_⟩
  rw [ZMod.card,ha]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

end TorsionRealization.Design.Palette
