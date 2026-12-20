import BlocksFactors

/-! # Batches of colors and the two reserved factors for each label -/
namespace TorsionRealization.Round
open Finset
open scoped Classical
noncomputable section
variable {n t : ℕ} {A : Type} [AddCommGroup A]

abbrev NZ (A : Type) [Zero A] := {a : A // a ≠ 0}

lemma card_nz [Fintype A] : Fintype.card (NZ A) = Fintype.card A - 1 := by
  simp [NZ, Fintype.card_subtype_compl]

def number [Fintype A] : NZ A ≃ Fin (Fintype.card A - 1) :=
  Fintype.equivFinOfCardEq card_nz

/-- Each batch has two consecutive colors in its first two positions. -/
structure Batches (n t : ℕ) (A : Type) [AddCommGroup A] where
  room : 2 ≤ t
  code : NZ A × Fin t → ZMod n
  inj : Function.Injective code
  adj : ∀ a, code (a,⟨1,room⟩) = code (a,⟨0,by omega⟩) + 1

namespace Batches

def consecutive [Fintype A] [NeZero n] (ht : 2 ≤ t)
    (hc : (Fintype.card A - 1) * t ≤ n) : Batches n t A := by
  let idx (z : NZ A × Fin t) := t * (number z.1).val + z.2.val
  have bound (z) : idx z < n := by
    have h := Nat.mul_le_mul_left t (number z.1).isLt
    rw [Nat.mul_succ, Nat.mul_comm t (Fintype.card A - 1)] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left z.2.isLt _) (h.trans hc)
  refine ⟨ht,fun z => (idx z : ZMod n),?_,?_⟩
  · intro z w h
    have e := congrArg ZMod.val h
    change (idx z : ZMod n).val = (idx w : ZMod n).val at e
    rw [ZMod.val_natCast_of_lt (bound z),ZMod.val_natCast_of_lt (bound w)] at e
    apply Prod.ext
    · have h' := congrArg (· / t) e
      simp only [idx,Nat.mul_add_div (by omega : t > 0),Nat.div_eq_of_lt z.2.isLt,
        Nat.div_eq_of_lt w.2.isLt, add_zero] at h'
      exact number.injective (Fin.ext h')
    · have h' := congrArg (· % t) e
      simp only [idx,Nat.mul_add_mod,Nat.mod_eq_of_lt z.2.isLt,
        Nat.mod_eq_of_lt w.2.isLt] at h'
      exact Fin.ext h'
  · intro a
    simp [idx]

variable (b : Batches n t A)

/-- A column permutation changes neither the support nor the multiplicities. -/
def read (σ : Fin t → Equiv.Perm (NZ A)) (j : ZMod n) : A :=
  if h : ∃ z, b.code z = j then (σ h.choose.2 h.choose.1).val else 0

def base := b.read (fun _ => Equiv.refl _)

lemma on_code (σ : Fin t → Equiv.Perm (NZ A)) (z : NZ A × Fin t) :
    b.read σ (b.code z) = (σ z.2 z.1).val := by
  have h : ∃ y, b.code y = b.code z := ⟨z,rfl⟩
  rw [read,dif_pos h,b.inj h.choose_spec]

lemma base_on (z : NZ A × Fin t) : b.base (b.code z) = z.1.val := b.on_code _ z

lemma unused {j} (h : ¬∃ z, b.code z = j) (σ : Fin t → Equiv.Perm (NZ A)) :
    b.read σ j = 0 := dif_neg h

lemma zero_status (σ : Fin t → Equiv.Perm (NZ A)) (j) : b.read σ j = 0 ↔ b.base j = 0 := by
  by_cases h : ∃ z, b.code z = j
  · obtain ⟨z,rfl⟩ := h
    rw [b.on_code, b.base_on]
    exact iff_of_false (σ _ _).2 z.1.2
  rw [b.unused h, base, b.unused h]

lemma multiplicity [NeZero n] (σ : Fin t → Equiv.Perm (NZ A)) (a : A) (ha : a ≠ 0) :
    hits (fun j => b.read σ j = a) = t := by
  let x : NZ A := ⟨a,ha⟩
  let place (i : Fin t) := b.code ((σ i).symm x,i)
  have inj : Function.Injective place := fun _ _ e => congrArg Prod.snd (b.inj e)
  have set : univ.filter (fun j => b.read σ j = a) = univ.image place := by
    ext j
    rw [mem_filter,mem_image, and_iff_right (mem_univ j)]
    constructor
    · intro e
      by_cases h : ∃ z, b.code z = j
      · obtain ⟨⟨y,i⟩,rfl⟩ := h
        rw [b.on_code] at e
        have k : σ i y = x := Subtype.ext e
        exact ⟨i,mem_univ i,by simp [place,← k]⟩
      exact (ha (e.symm.trans (b.unused h σ))).elim
    · rintro ⟨i,_,rfl⟩
      simp [place,b.on_code,x]
  rw [hits.eq_card,set,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

end Batches
end
end TorsionRealization.Round
