import TowerStandardStep

/-!
# The descent step for nontrivial base groups

The assumed coordinate action at the upper rank need agree with the
coset action only at the level of fixed-point counts. All smaller
support counts used below follow from the tower relation.
-/

noncomputable section
namespace Critical.Descent
open Gaetz
open scoped Classical

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
  {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def models (i : ∀ n, G n →* G (n+1)) {n : ℕ}
    (e : G (n+1) ≃* Wreath (G 1) (n+1)) : Prop :=
  ∀ x, fixed (i n) x = fixedCount (e x)

theorem size_first (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) : Fintype.card (G 1) = r := by
  simpa using tower_order h0 hi ht 1

theorem support_model (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) {n : ℕ} {e : G (n+1) ≃* Wreath (G 1) (n+1)}
    (he : models i e) (x : G (n+1)) : supportCount (e x) = moved (i n) x := by
  rw [moved,index_eq hi ht,he,← size_first h0 hi ht,mul_comm,← support_add_fixed (e x),
    Nat.add_sub_cancel]

theorem fixed_pivot_many (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 2 ≤ r) {n : ℕ} {e : G (n+2) ≃* Wreath (G 1) (n+2)}
    (he : models i e) : ∃ j, ∀ x, fixes (e (i (n+1) x)) j := by
  let f := e.toMonoidHom.comp (i (n+1))
  let J := f.range
  let iso : G (n+1) ≃* J := MonoidHom.ofInjective (f := f) (e.injective.comp (hi _))
  have hi' (x : G (n+1)) : (iso x).val = e (i (n+1) x) := rfl
  have hcard := size_first h0 hi ht
  have hct : Nat.card {w : J // supportCount w.val = Fintype.card (G 1)} =
      (n+1)*(Fintype.card (G 1)-1) := by
    rw [hcard,← count_minimal h0 hi ht (by omega : 0 < r) n]
    apply Nat.card_congr
    symm
    apply iso.toEquiv.subtypeEquiv
    intro x
    change moved (i n) x = r ↔ supportCount (e (i (n+1) x)) = r
    rw [support_model h0 hi ht he,moved_succ hi ht]
  have hfix : ∀ w ∈ J, 0 < fixedCount w := by
    rintro _ ⟨x,rfl⟩
    change 0 < fixedCount (e (i (n+1) x))
    rw [← he,fixed_succ hi ht]
    omega
  obtain ⟨j,_,_,hj⟩ := fixes_pivot J (by omega) hct hfix
  exact ⟨j,fun x => hj _ ⟨x,rfl⟩⟩

theorem descend_pivot (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) {n : ℕ} (e : G (n+2) ≃* Wreath (G 1) (n+2)) (he : models i e)
    (hj : ∃ j, ∀ x, fixes (e (i (n+1) x)) j) :
    ∃ (b : Wreath (G 1) (n+2)) (d : G (n+1) ≃* Wreath (G 1) (n+1)), models i d ∧
      ∀ x, MulAut.conj b (e (i (n+1) x)) = stdIncl (G 1) (n+1) (d x) := by
  obtain ⟨j,hj⟩ := hj
  let b := bringLast (G 1) j
  let f := (e.trans (MulAut.conj b)).toMonoidHom.comp (i (n+1))
  have hf : Function.Injective f := (e.trans (MulAut.conj b)).injective.comp (hi _)
  have hc : Nat.card (G (n+1)) = Nat.card (Wreath (G 1) (n+1)) := by
    rw [Nat.card_eq_fintype_card,tower_order h0 hi ht,wreath_card,size_first h0 hi ht]
  obtain ⟨d,hd⟩ := lower_iso f hf hc (fun x => to_last (hj x))
  refine ⟨b,d,?_,hd⟩
  intro x
  have h := congrArg fixedCount (hd x)
  change fixedCount (MulAut.conj b (e (i (n+1) x))) = _ at h
  rw [fixedCount_conj,← he,fixed_succ hi ht,fixed_std,size_first h0 hi ht] at h
  exact Nat.add_right_cancel h

end Critical.Descent
