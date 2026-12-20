import SpreadGeneralPack

/-! # The strict inequality and exact deficit in equation (2) -/
namespace TorsionRealization.Core.Lines
open Direct Finset
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] [Fintype A] {j k : ℕ}

def parameter (A : Type) [Fintype A] (j : ℕ) := Fintype.card A * (3^j - 1)

def outsideCount (A : Type) [AddCommGroup A] [Fintype A] (j : ℕ) :=
  1 + 3^j * classes A

omit [AddCommGroup A] in
theorem shifts (ha : 3 ≤ Fintype.card A) (ht : Fintype.card A + 1 ≤ 3^j) :
    ∃ O : Finset (Ternary j), 0 ∉ O ∧ O.card = 3^j - Fintype.card A + 1 ∧
      2 ≤ O.card ∧ O.card ≤ 3^j - 1 := by
  obtain ⟨O,hO,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Ternary j)).erase 0)
    (n := 3^j - Fintype.card A + 1)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,card_ternary]; omega)
  exact ⟨O,fun h => notMem_erase _ _ (hO h),hs,by omega,by omega⟩

/-- Twice the difference between the prescribed active count and
the outside count is t (1 + I/3) − h, strictly positive. -/
theorem gap (e : Two A ≃+ (Fin (2*k) → ZMod 2)) (ht : Fintype.card A + 1 ≤ 3^j) :
    outsideCount A j < 1 + parameter A j / 2 ∧
    2 * (1 + parameter A j / 2 - outsideCount A j) =
      3^j * (1 + involutions A / 3) - Fintype.card A := by
  obtain ⟨K,fK,_,hK,h⟩ := pack_exists e
  rw [hK] at h
  have he : Even (parameter A j) := by
    apply Even.mul_left
    have ho : Odd (3^j) := Odd.pow (by decide : Odd 3)
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega
  rw [Nat.even_iff] at he
  have hp : Fintype.card A < 3^j * (1 + involutions A / 3) :=
    lt_of_lt_of_le ht (Nat.le_mul_of_pos_right _ (by omega))
  have balance : 2 * outsideCount A j + 3^j * (1 + involutions A / 3) =
      parameter A j + Fintype.card A + 2 := by
    calc
      _ = (2 * classes A + involutions A / 3 + 1) * 3^j + 2 := by
          unfold outsideCount
          ring
      _ = _ := by
          have ht' : 3^j - 1 + 1 = 3^j := Nat.sub_add_cancel (by omega)
          rw [h,parameter,← Nat.mul_succ,Nat.succ_eq_add_one,ht']
  omega

theorem large_pack (e : Two A ≃+ (Fin (2*k) → ZMod 2)) (ht : Fintype.card A + 1 ≤ 3^j) :
    ∃ (K : Type) (_ : Fintype K) (_ : Pack A K),
      Fintype.card K = classes A ∧
      Fintype.card (K × Ternary j) + 1 = outsideCount A j ∧
      2 * (Fintype.card (K × Ternary j) + 1) < parameter A j + 2 := by
  obtain ⟨K,fK,p,hK,_⟩ := pack_exists e
  have hc : Fintype.card (K × Ternary j) + 1 = outsideCount A j := by
    rw [Fintype.card_prod,card_ternary,hK,outsideCount,mul_comm,add_comm]
  refine ⟨K,fK,p,hK,hc,?_⟩
  have := (gap e ht).1
  omega

end
end TorsionRealization.Core.Lines
