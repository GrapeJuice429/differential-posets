import SpreadGeneralLines
import SpreadShifts

/-!
# The label partition for a general shifted star

Pad an opposite pair by a single zero, so the two sorts of orbits use
the same three slots. The equivalences with the orbits give uniqueness
of every nonzero entry and also count the rows of both sorts.
-/

namespace TorsionRealization.Core.Lines
open Direct
open scoped Classical
noncomputable section

variable {A I J : Type} [AddCommGroup A]
    (p : I × Fin 2 ≃ Ordinary A) (q : J × Fin 3 ≃ Involution A)

def entries : I ⊕ J → Fin 3 → A
  | .inl i => Fin.snoc (α := fun _ : Fin 3 => A) (fun j => (p (i,j)).val) 0
  | .inr i => fun j => (q (i,j)).val.val

lemma pair_entry (i : I) (j : Fin 2) :
    entries p q (.inl i) j.castSucc = (p (i,j)).val := by
  rw [entries,Fin.snoc_castSucc]

lemma pair_end (i : I) : entries p q (.inl i) (Fin.last 2) = 0 := by
  rw [entries,Fin.snoc_last]

lemma pair_nonzero (a : Ordinary A) : a.val ≠ 0 :=
  fun h => a.property (h.symm ▸ (Two A).zero_mem)

lemma live (i : I ⊕ J) (j : Fin 2) : entries p q i j.castSucc ≠ 0 := by
  cases i with
  | inl i =>
    rw [pair_entry]
    exact pair_nonzero _
  | inr i => exact fun h => (q (i,j.castSucc)).property (Subtype.ext h)

lemma cover (a : A) (ha : a ≠ 0) :
    ∃! z : (I ⊕ J) × Fin 3, entries p q z.1 z.2 = a := by
  by_cases h : a ∈ Two A
  · let b : Involution A := ⟨⟨a,h⟩,fun hb => ha (congrArg Subtype.val hb)⟩
    let loc (z : J × Fin 3) : (I ⊕ J) × Fin 3 := (.inr z.1,z.2)
    refine ⟨loc (q.symm b),?_,?_⟩
    · change (q (q.symm b)).val.val = a
      rw [q.apply_symm_apply]
    rintro ⟨i|i,j⟩ he
    · change entries p q (.inl i) j = a at he
      induction j using Fin.lastCases with
      | last => exact (ha (he.symm.trans (pair_end p q i))).elim
      | cast j =>
        rw [pair_entry] at he
        exact ((p (i,j)).property (he.symm ▸ h)).elim
    exact congrArg loc (q.apply_eq_iff_eq_symm_apply.mp
      (show q (i,j) = b from Subtype.ext (Subtype.ext he)))
  let b : Ordinary A := ⟨a,h⟩
  let loc (z : I × Fin 2) : (I ⊕ J) × Fin 3 := (.inl z.1,z.2.castSucc)
  refine ⟨loc (p.symm b),?_,?_⟩
  · change entries p q (.inl (p.symm b).1) (p.symm b).2.castSucc = a
    rw [pair_entry,Prod.mk.eta,p.apply_symm_apply]
  rintro ⟨i|i,j⟩ he
  · change entries p q (.inl i) j = a at he
    induction j using Fin.lastCases with
    | last => exact (ha (he.symm.trans (pair_end p q i))).elim
    | cast j =>
      rw [pair_entry] at he
      exact congrArg loc (p.apply_eq_iff_eq_symm_apply.mp
        (show p (i,j) = b from Subtype.ext he))
  change (q (i,j)).val.val = a at he
  exact (h (he ▸ (q (i,j)).val.property)).elim

def pack (hp : ∀ i, (p (i,1)).val = -(p (i,0)).val)
    (hq : ∀ i, (q (i,2)).val = -((q (i,0)).val + (q (i,1)).val)) :
    Pack A (I ⊕ J) where
  val := entries p q
  first i := live p q i 0
  second i := live p q i 1
  third := by
    rintro (i|i)
    · change entries p q (.inl i) (Fin.last 2) =
        -(entries p q (.inl i) (0 : Fin 2).castSucc + entries p q (.inl i) (1 : Fin 2).castSucc)
      rw [pair_end,pair_entry,pair_entry,hp,add_neg_cancel,neg_zero]
    exact congrArg Subtype.val (hq i)
  cover := cover p q

variable [Fintype A]

/-- Number I of nonzero involutions. -/
def involutions (A : Type) [AddCommGroup A] [Fintype A] := Fintype.card (Two A) - 1

/-- Number of label orbits contributing to a parallel class. -/
def classes (A : Type) [AddCommGroup A] [Fintype A] :=
  (Fintype.card A - 1 - involutions A) / 2 + involutions A / 3

lemma involutions_le : involutions A + 1 ≤ Fintype.card A := by
  unfold involutions
  rw [Nat.sub_add_cancel Fintype.card_pos]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

include p in
lemma count_pairs [Fintype I] :
    Fintype.card I * 2 = Fintype.card A - 1 - involutions A := by
  have h := Fintype.card_congr p
  rw [Fintype.card_prod,Fintype.card_fin,
    Fintype.card_subtype_compl (fun a : A => a ∈ Two A)] at h
  change Fintype.card I * 2 = Fintype.card A - Fintype.card (Two A) at h
  unfold involutions
  have := Fintype.card_pos (α := Two A)
  omega

include q in
lemma count_triples [Fintype J] : Fintype.card J * 3 = involutions A := by
  have h := Fintype.card_congr q
  rw [Fintype.card_prod,Fintype.card_fin,
    Fintype.card_subtype_compl (fun a : Two A => a = 0)] at h
  simpa [involutions] using h

/-- All nonzero labels occur once. The exact row count also gives
twice the row count in a form convenient for equation (2). -/
theorem pack_exists {k : ℕ} (e : Two A ≃+ (Fin (2*k) → ZMod 2)) :
    ∃ (K : Type) (_ : Fintype K) (_ : Pack A K),
      Fintype.card K = classes A ∧
      2 * Fintype.card K + involutions A / 3 + 1 = Fintype.card A := by
  obtain ⟨U,fu,b,hb⟩ := pairs A
  obtain ⟨W,fw,c,hc⟩ := triples e
  have hs := count_pairs b
  have ht := count_triples c
  have hi := involutions_le (A := A)
  refine ⟨U ⊕ W,inferInstance,pack b c hb hc,?_⟩
  rw [Fintype.card_sum,classes]
  omega

end
end TorsionRealization.Core.Lines
