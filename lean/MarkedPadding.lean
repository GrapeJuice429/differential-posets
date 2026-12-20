import MarkedDesign
import Mathlib.GroupTheory.Exponent

/-!
# The auxiliary group of §5.2

Adjoin the cyclic group of order N². If the resulting 2-torsion has
dimension t, a further t+2 binary factors give dimension 2(t+1).
This covers trivial marked subgroups and the empty family as well.
-/
namespace TorsionRealization.Direct
noncomputable section
open scoped Classical
variable {H E : Type} [AddCommGroup H] [AddCommGroup E]

lemma binary_coords (H : Type) [AddCommGroup H] [Finite H] :
    ∃ t : ℕ, Nonempty (Two H ≃+ (Fin t → ZMod 2)) := by
  letI : Module (ZMod 2) (Two H) := AddSubgroup.torsionBy.zmodModule (n := 2)
  exact ⟨_,⟨(Module.finBasis (ZMod 2) (Two H)).equivFun.toAddEquiv⟩⟩

abbrev Bits (n : ℕ) := Fin n → ZMod 2

lemma bits_zero (n : ℕ) (x : Bits n) : (2 : ℕ) • x = 0 := by
  funext i
  change (2 : ℕ) • x i = 0
  rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2),zero_mul]

lemma pair_member {B C : Type} [AddCommGroup B] [AddCommGroup C] (b : B) (c : C) :
    (b,c) ∈ Two (B × C) ↔ (2 : ℕ) • b = 0 ∧ (2 : ℕ) • c = 0 := by
  exact (AddSubgroup.torsionBy.nsmul_iff (n := 2) (x := (b,c))).trans Prod.ext_iff

def extra_two (H E : Type) [AddCommGroup H] [AddCommGroup E] (n : ℕ) :
    Two (H × E × Bits n) ≃+ Two (H × E) × Bits n where
  toFun a := (⟨(a.val.1,a.val.2.1), (pair_member _ _).mpr (by
    have p := (pair_member _ _).mp a.property
    exact ⟨p.1,congrArg Prod.fst p.2⟩)⟩,a.val.2.2)
  invFun t := ⟨(t.1.val.1,t.1.val.2,t.2), (pair_member _ _).mpr (by
    have p := (pair_member _ _).mp t.1.property
    exact ⟨p.1,Prod.ext p.2 (bits_zero _ _)⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem choose_auxiliary (H : Type) [AddCommGroup H] [Finite H] (N : ℕ) (hn : 0 < N) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E) (k : ℕ),
      N^2 ∣ Fintype.card E ∧ 0 < k ∧ Nonempty (Two (H × E) ≃+ Bits (2*k)) := by
  haveI : NeZero (N^2) := ⟨by positivity⟩
  obtain ⟨t,⟨e⟩⟩ := binary_coords (H × ZMod (N^2))
  let B := Bits (t+2)
  let E := ZMod (N^2) × B
  refine ⟨E,inferInstance,inferInstance,t+1,?_,by omega,?_⟩
  · rw [Fintype.card_prod,ZMod.card]
    exact dvd_mul_right _ _
  exact ⟨((extra_two H (ZMod (N^2)) (t+2)).trans (e.prodCongr (AddEquiv.refl B))).trans
    (splitPower (ZMod 2) (by omega : 2*(t+1) = t + (t+2))).symm⟩

theorem large_of_binary_dimension [Fintype H] {k : ℕ} (hk : 0 < k)
    (e : Two H ≃+ Bits (2*k)) : 3 ≤ Fintype.card H := by
  haveI : Fintype (Two H) := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective (fun x : Two H => x.val) Subtype.val_injective
  rw [Fintype.card_congr e.toEquiv,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  exact le_trans (by decide : 3 ≤ 2^2)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2*k)).trans h)

end
end TorsionRealization.Direct
