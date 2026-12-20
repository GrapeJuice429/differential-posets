import SpreadMidpoint
import SpreadGeneral

/-! # Shifted local stars at odd index orders

The counts from (2) and the presentation of each core star hold at
every odd order t bigger than the label group order h, provided there
is a triangle decomposition when 3 divides h. The corollary at t = 6m+1
requires no design assumptions.
-/
namespace TorsionRealization.Core.Lines
open Direct Finset
open scoped Classical
noncomputable section

variable {A V : Type} [AddCommGroup A] [Fintype A] {t k : ℕ} [NeZero t]
    (e : Two A ≃+ (Fin (2*k) → ZMod 2)) (ha : 3 ≤ Fintype.card A)
    (ht : Fintype.card A < t) (odd : Odd t)
    (sts : 3 ∣ Fintype.card A → Nonempty (Steiner (ZMod t)))
    {S : Finset V} {a : V → A}

include e ht in
lemma odd_pack :
    ∃ (K : Type) (_ : Fintype K) (_ : Pack A K), Fintype.card K = classes A ∧
      Fintype.card (K × ZMod t) + 1 = 1 + t * classes A ∧
      2 * (Fintype.card (K × ZMod t) + 1) < Fintype.card A * (t-1) + 2 := by
  obtain ⟨K,fK,p,hK,h⟩ := pack_exists e
  refine ⟨K,fK,p,hK,?_,?_⟩
  · rw [Fintype.card_prod,ZMod.card,hK,mul_comm,add_comm]
  rw [Fintype.card_prod,ZMod.card]
  have a := Nat.mul_le_mul_right t (by omega : 2 * Fintype.card K + 1 ≤ Fintype.card A)
  rw [add_mul,one_mul,mul_assoc] at a
  have b : Fintype.card A * (t-1) + Fintype.card A = Fintype.card A * t := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ t)]
  omega

include e ha ht in
theorem midpoint_grid (O : Finset (ZMod t)) (h0 : 0 ∉ O)
    (hO : O.card = t - Fintype.card A + 1) :
    ∃ (K : Type) (_ : Fintype K) (p : Pack A K),
      let B := (p.midpointSpread odd (Pack.constantRule sts) O h0).blocks
      Fintype.card K = classes A ∧
      Local (Fintype.card A * (t-1)) (slots A O) Prod.fst B ∧
      (∀ d ∈ O, reps B (0,d) = 1 + t * classes A) ∧
      Presents (slots A O) Prod.fst B := by
  obtain ⟨K,fK,p,hK,hc,low⟩ := odd_pack e ht
  let D := p.midpointSpread odd (Pack.constantRule sts) O h0
  have hid : Chart (slots A O) (slots A O) id := ⟨Set.injOn_id _,by simp⟩
  have L : Local (Fintype.card A * (t-1)) (slots A O) Prod.fst D.blocks := by
    have h := D.transport (a := Prod.fst) ha (by omega) (total_if_even_binary_dimension e)
      (by rw [ZMod.card]) low hid (fun _ _ => rfl)
    simpa [rename] using h
  exact ⟨K,fK,p,hK,L,fun d hd => (D.blank_count ha hd).trans hc,
    presents L Fintype.card_pos (multiplicity O)⟩

include e ha ht odd sts in
theorem midpoint_star (size : S.card = Fintype.card A * (t-1) + 1)
    (count : ∀ b, b ≠ 0 → hits (fun v : S => a v = b) = t) :
    ∃ B, Local (Fintype.card A * (t-1)) S a B ∧
      (∀ v ∈ S, a v = 0 → reps B v = 1 + t * classes A) ∧
      (∀ v ∈ S, a v ≠ 0 → reps B v = 1 + Fintype.card A * (t-1) / 2) ∧
      Presents S a B := by
  obtain ⟨O,hO,hs⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod t)).erase 0)
    (n := t - Fintype.card A + 1)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]; omega)
  have h0 : 0 ∉ O := fun h => notMem_erase _ _ (hO h)
  obtain ⟨K,fK,p,_,hc,low⟩ := odd_pack e ht
  obtain ⟨B,L,_,out⟩ := (p.midpointSpread odd (Pack.constantRule sts) O h0).realize
    ha (by omega) (total_if_even_binary_dimension e) (by rw [ZMod.card]) low
    (by rw [ZMod.card]; omega) size (by rw [ZMod.card]; exact count)
  exact ⟨B,L,fun _ hv hz => (out _ hv hz).trans hc,active_count L,presents L
    (by omega : 0 < t) count⟩

include e ha in
theorem six_star (m : ℕ) (room : Fintype.card A ≤ 6*m)
    (size : S.card = Fintype.card A * (6*m) + 1)
    (count : ∀ b, b ≠ 0 → hits (fun v : S => a v = b) = 6*m+1) :
    ∃ B, Local (Fintype.card A * (6*m)) S a B ∧
      (∀ v ∈ S, a v = 0 → reps B v = 1 + (6*m+1) * classes A) ∧
      (∀ v ∈ S, a v ≠ 0 → reps B v = 1 + Fintype.card A * (6*m) / 2) ∧
      Presents S a B := by
  exact midpoint_star e ha (by omega : Fintype.card A < 6*m+1) (by rw [Nat.odd_iff]; omega)
    (fun _ => Pack.six_one m (by omega)) size count

end
end TorsionRealization.Core.Lines
