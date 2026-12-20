/-
Adapted from Ali Uyar, “Gaetz's conjecture on r-dual towers of finite groups,
proved in Lean 4” (2026). The statement is credited to @romechenko.
Source: https://github.com/aliuyar1234/open-math-agents/tree/f8f9b1999cda7afdac18c72cb1bc86382e5a703f
Files: statements/arxiv-1803.11168.lean and proofs/arxiv-1803.11168.lean
License: Apache 2.0. See TowerUyar-LICENSE.txt.
Changes: split and reorganized the proof, ported it to Lean and mathlib
4.24.0, and placed it in the Critical namespace. No theorem statement
from the original statement file is imported as a hypothesis.
-/
import TowerUyarCharacters
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

open Critical

namespace Critical.Gaetz

/-- A standard tableau in growth order. Its nth box is entered after each smaller box. -/
structure GrowthTableau (n : ℕ) where
  box : Fin n → ℕ × ℕ
  inj : Function.Injective box
  prior : ∀ i b, b < box i → ∃ j < i, box j = b

variable {n : ℕ}

theorem growth_ext {T U : GrowthTableau n} (h : ∀ i, T.box i = U.box i) : T = U := by
  cases T
  cases U
  congr
  exact funext h

def growthShape (T : GrowthTableau n) : YoungDiagram where
  cells := Finset.univ.image T.box
  isLowerSet := by
    intro b a h ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain hlt | rfl := lt_or_eq_of_le h
    · obtain ⟨j,_,rfl⟩ := T.prior i _ hlt
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem growthShape_card (T : GrowthTableau n) : (growthShape T).cells.card = n := by
  simp [growthShape,Finset.card_image_of_injective _ T.inj]

def cellContent (b : ℕ × ℕ) : ℤ := (b.2 : ℤ) - b.1

theorem content_comparable (a b : ℕ × ℕ) (h : cellContent a = cellContent b) : a ≤ b ∨ b ≤ a := by
  obtain ⟨i,j⟩ := a
  obtain ⟨u,v⟩ := b
  change (j : ℤ)-i = (v : ℤ)-u at h
  change i ≤ u ∧ j ≤ v ∨ u ≤ i ∧ v ≤ j
  omega

/-- A sequence of contents recovers every box, even across different final shapes. -/
theorem growth_content_injective :
    Function.Injective (fun T : GrowthTableau n => fun i => cellContent (T.box i)) := by
  intro T U he
  apply growth_ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hn (A B : GrowthTableau n) (h : ∀ j < i, A.box j = B.box j) : ¬ A.box i < B.box i := by
      intro hl
      obtain ⟨j,hj,hb⟩ := B.prior i _ hl
      exact hj.ne (A.inj ((h j hj).trans hb))
    obtain hab | hba := content_comparable _ _ (congrFun he i)
    · exact (eq_of_le_of_not_lt hab (hn T U ih))
    · exact (eq_of_le_of_not_lt hba (hn U T (fun j hj => (ih j hj).symm))).symm

def growthPrefix (T : GrowthTableau (n+1)) : GrowthTableau n where
  box i := T.box i.castSucc
  inj := T.inj.comp (Fin.castSucc_injective n)
  prior i b h := by
    obtain ⟨j,hj,he⟩ := T.prior i.castSucc b h
    have hj' : j.val < i.val := hj
    exact ⟨⟨j.val,lt_trans hj' i.isLt⟩,hj',he⟩

theorem growth_last_fresh (T : GrowthTableau (n+1)) :
    T.box (Fin.last n) ∉ growthShape (growthPrefix T) := by
  intro h
  change _ ∈ Finset.univ.image (growthPrefix T).box at h
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
  exact Fin.castSucc_ne_last j (T.inj he)

theorem growthShape_prefix (T : GrowthTableau (n+1)) :
    (growthShape T).cells = insert (T.box (Fin.last n)) (growthShape (growthPrefix T)).cells := by
  ext b
  change _ ∈ Finset.univ.image T.box ↔ _ ∈ insert _ (Finset.univ.image _)
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    exact Fin.lastCases (Or.inl rfl) (fun k => Or.inr ⟨k,rfl⟩) j
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨Fin.last n,rfl⟩
    · exact ⟨j.castSucc,rfl⟩

def growthAppend (T : GrowthTableau n) (b : ℕ × ℕ) (fresh : b ∉ growthShape T)
    (corner : ∀ a < b, a ∈ growthShape T) : GrowthTableau (n+1) where
  box := Fin.lastCases b T.box
  inj := by
    change b ∉ Finset.univ.image T.box at fresh
    intro j k
    induction j using Fin.lastCases <;> induction k using Fin.lastCases <;>
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
    · simp
    · intro he
      exact (fresh (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · intro he
      exact (fresh (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · exact fun he => congrArg Fin.castSucc (T.inj he)
  prior := by
    intro i a ha
    induction i using Fin.lastCases with
    | last =>
      change ∀ a < b, a ∈ Finset.univ.image T.box at corner
      obtain ⟨j,_,he⟩ := Finset.mem_image.mp (corner a (by simpa using ha))
      exact ⟨j.castSucc,Fin.castSucc_lt_last j,by simpa using he⟩
    | cast j =>
      obtain ⟨l,hl,he⟩ := T.prior j a (by simpa using ha)
      exact ⟨l.castSucc,Fin.castSucc_lt_castSucc_iff.mpr hl,by simpa using he⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {M : Type} [Monoid M]

structure AdjacentLaws (s : ℕ → M) (n : ℕ) : Prop where
  square : ∀ i < n, s i * s i = 1
  far : ∀ i j, i+1 < j → j < n → s i * s j = s j * s i
  braid : ∀ i, i+1 < n → s i * s (i+1) * s i = s (i+1) * s i * s (i+1)

def adjacentSegment (s : ℕ → M) (j : ℕ) : ℕ → M
  | 0 => 1
  | l+1 => s j * adjacentSegment s (j+1) l

theorem segment_commute {s : ℕ → M} {n : ℕ} (h : AdjacentLaws s n) (i j l : ℕ)
    (hij : i+1 < j) (hn : j+l ≤ n) :
    s i * adjacentSegment s j l = adjacentSegment s j l * s i := by
  induction l generalizing j with
  | zero => simp [adjacentSegment]
  | succ l ih =>
    rw [adjacentSegment,← mul_assoc,h.far i j hij (by omega),mul_assoc,
      ih (j+1) (by omega) (by omega),mul_assoc]

theorem segment_slide {s : ℕ → M} {n : ℕ} (h : AdjacentLaws s n) (i j l : ℕ)
    (hji : j < i) (hi : i < j+l) (hn : j+l ≤ n) :
    s i * adjacentSegment s j l = adjacentSegment s j l * s (i-1) := by
  induction l generalizing j with
  | zero => omega
  | succ l ih =>
    by_cases he : i = j+1
    · subst i
      cases l with
      | zero => omega
      | succ l =>
        simp only [adjacentSegment,Nat.add_sub_cancel]
        rw [← mul_assoc (s j) (s (j+1)),← mul_assoc,← mul_assoc (s (j+1)) (s j),← h.braid j (by omega)]
        simp only [mul_assoc]
        rw [segment_commute h j (j+1+1) l (by omega) (by omega)]
    · rw [adjacentSegment,← mul_assoc,← h.far j i (by omega) (by omega),mul_assoc,
        ih (j+1) (by omega) (by omega) (by omega),mul_assoc]

noncomputable def adjacentForms (s : ℕ → M) : ℕ → Finset M
  | 0 => {1}
  | n+1 => by
    classical
    exact Finset.image₂ (fun j x => adjacentSegment s j (n+1-j) * x)
      (Finset.range (n+2)) (adjacentForms s n)

theorem one_mem_adjacentForms (s : ℕ → M) (n : ℕ) : 1 ∈ adjacentForms s n := by
  classical
  induction n with
  | zero => simp [adjacentForms]
  | succ n ih =>
    apply Finset.mem_image₂.mpr
    exact ⟨n+1,by simp,1,ih,by simp [adjacentSegment]⟩

theorem adjacentForms_stable {s : ℕ → M} {n : ℕ} (h : AdjacentLaws s n)
    (i : ℕ) (hi : i < n) (x : M) (hx : x ∈ adjacentForms s n) : s i*x ∈ adjacentForms s n := by
  classical
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    have h' : AdjacentLaws s n := ⟨fun i hi => h.square i (by omega),
      fun i j hij hj => h.far i j hij (by omega),fun i hi => h.braid i (by omega)⟩
    obtain ⟨j,hj,y,hy,rfl⟩ := Finset.mem_image₂.mp hx
    have hj' : j ≤ n+1 := by have := Finset.mem_range.mp hj; omega
    apply Finset.mem_image₂.mpr
    by_cases hlo : i+1 < j
    · refine ⟨j,hj,s i*y,ih h' i (by omega) y hy,?_⟩
      rw [← mul_assoc,← segment_commute h i j _ hlo (by omega),mul_assoc]
    by_cases hpre : i+1 = j
    · subst j
      refine ⟨i,by simp; omega,y,hy,?_⟩
      rw [show n+1-i = (n+1-(i+1))+1 by omega,adjacentSegment,mul_assoc]
    by_cases heq : i = j
    · subst j
      refine ⟨i+1,by simp; omega,y,hy,?_⟩
      rw [show n+1-i = (n+1-(i+1))+1 by omega,adjacentSegment,← mul_assoc,← mul_assoc,h.square i hi,one_mul]
    · refine ⟨j,hj,s (i-1)*y,ih h' _ (by omega) y hy,?_⟩
      rw [← mul_assoc,← segment_slide h i j _ (by omega) (by omega) (by omega),mul_assoc]

theorem adjacentForms_card (s : ℕ → M) (n : ℕ) : (adjacentForms s n).card ≤ (n+1).factorial := by
  classical
  induction n with
  | zero => simp [adjacentForms]
  | succ n ih =>
    have h := Finset.card_image₂_le (f := fun j x => adjacentSegment s j (n+1-j) * x)
      (s := Finset.range (n+2)) (t := adjacentForms s n)
    simpa only [adjacentForms,Finset.card_range,Nat.factorial_succ (n+1)] using h.trans (Nat.mul_le_mul_left _ ih)

end Critical.Gaetz

namespace Critical.Gaetz

noncomputable def seminormalDiag (x y : ℤ) : ℂ := ((y : ℂ) - x)⁻¹

/-- At the two forbidden distances the switched tableau has coefficient zero. -/
noncomputable def seminormalOff (x y : ℤ) : ℂ :=
  if y-x = 1 ∨ x-y = 1 then 0 else 1 + seminormalDiag x y

theorem seminormalDiag_flip (x y : ℤ) : seminormalDiag y x = -seminormalDiag x y := by
  simp [seminormalDiag,← inv_neg,neg_sub]

theorem seminormalOff_flip (x y : ℤ) :
    seminormalOff x y * seminormalOff y x = 1 - seminormalDiag x y ^ 2 := by
  unfold seminormalOff
  simp only [show (x-y = 1 ∨ y-x = 1) ↔ (y-x = 1 ∨ x-y = 1) from or_comm,seminormalDiag_flip x y]
  split_ifs with h
  · rcases h with h | h
    · have he : (y : ℂ)-x = 1 := by exact_mod_cast h
      simp [seminormalDiag,he]
    · have he : (y : ℂ)-x = -1 := by exact_mod_cast (show y-x = -1 by omega)
      simp [seminormalDiag,he]
  · ring

theorem seminormal_three_diags (x y z : ℤ) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    seminormalDiag x y * seminormalDiag y z =
      (seminormalDiag x y + seminormalDiag y z) * seminormalDiag x z := by
  have ha : (y : ℂ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy.symm)
  have hb : (z : ℂ) - y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hyz.symm)
  have hc : (z : ℂ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxz.symm)
  unfold seminormalDiag
  field_simp
  ring

noncomputable def seminormalPair (x y : ℤ) (u v : ℂ) : ℂ :=
  seminormalDiag x y * u + seminormalOff x y * v

theorem seminormal_square (x y : ℤ) (u v : ℂ) :
    seminormalPair x y (seminormalPair x y u v) (seminormalPair y x v u) = u := by
  unfold seminormalPair
  rw [seminormalDiag_flip x y]
  linear_combination u * seminormalOff_flip x y

noncomputable def seminormalLeft (F : ℤ → ℤ → ℤ → ℂ) (x y z : ℤ) : ℂ :=
  seminormalPair x y (F x y z) (F y x z)

noncomputable def seminormalRight (F : ℤ → ℤ → ℤ → ℂ) (x y z : ℤ) : ℂ :=
  seminormalPair y z (F x y z) (F x z y)

/-- The three-label braid identity, including blocked row and column switches. -/
theorem seminormal_braid (F : ℤ → ℤ → ℤ → ℂ) (x y z : ℤ)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    seminormalLeft (seminormalRight (seminormalLeft F)) x y z =
      seminormalRight (seminormalLeft (seminormalRight F)) x y z := by
  simp only [seminormalLeft,seminormalRight,seminormalPair]
  rw [seminormalDiag_flip x y,seminormalDiag_flip y z]
  linear_combination
    (F x y z * (seminormalDiag x y - seminormalDiag y z) +
      F y x z * seminormalOff x y - F x z y * seminormalOff y z) * seminormal_three_diags x y z hxy hyz hxz +
    F x y z * seminormalDiag x z * seminormalOff_flip x y -
    F x y z * seminormalDiag x z * seminormalOff_flip y z

end Critical.Gaetz

namespace Critical.Gaetz

variable {n : ℕ}

theorem growth_order (T : GrowthTableau n) {i j : Fin n} (h : T.box i < T.box j) : i < j := by
  obtain ⟨k,hk,he⟩ := T.prior j _ h
  exact T.inj he ▸ hk

theorem growth_adjacent_cover (T : GrowthTableau (n+1)) (i : Fin n)
    (h : T.box i.castSucc < T.box i.succ) : T.box i.castSucc ⋖ T.box i.succ := by
  refine ⟨h,fun b hb hb' => ?_⟩
  obtain ⟨k,hk,rfl⟩ := T.prior i.succ b hb'
  have hh := growth_order T hb
  change k.val < i.val+1 at hk
  change i.val < k.val at hh
  omega

def axialDistance (T : GrowthTableau (n+1)) (i : Fin n) : ℤ :=
  cellContent (T.box i.succ) - cellContent (T.box i.castSucc)

theorem axialDistance_cover (T : GrowthTableau (n+1)) (i : Fin n)
    (h : T.box i.castSucc < T.box i.succ) : axialDistance T i = 1 ∨ axialDistance T i = -1 := by
  have hc := Prod.covBy_iff.mp (growth_adjacent_cover T i h)
  simp only [Order.covBy_iff_add_one_eq] at hc
  unfold axialDistance cellContent
  omega

theorem axialDistance_incomparable (T : GrowthTableau (n+1)) (i : Fin n)
    (h : ¬ T.box i.castSucc < T.box i.succ) : axialDistance T i ≤ -2 ∨ 2 ≤ axialDistance T i := by
  have neq : T.box i.castSucc ≠ T.box i.succ := T.inj.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ i).ne
  have hab : ¬ T.box i.castSucc ≤ T.box i.succ := fun he => h (lt_of_le_of_ne he neq)
  have hba : ¬ T.box i.succ ≤ T.box i.castSucc := fun he =>
    (show i.castSucc < i.succ from Fin.castSucc_lt_succ i).not_gt (growth_order T (lt_of_le_of_ne he neq.symm))
  rw [Prod.le_def] at hab hba
  unfold axialDistance cellContent
  omega

theorem axialDistance_ne_zero (T : GrowthTableau (n+1)) (i : Fin n) : axialDistance T i ≠ 0 := by
  by_cases h : T.box i.castSucc < T.box i.succ
  · rcases axialDistance_cover T i h with h | h <;> omega
  · rcases axialDistance_incomparable T i h with h | h <;> omega

theorem adjacent_reorder_lt (i : Fin n) {j k : Fin (n+1)} (hj : j < k)
    (hpair : ¬ (j = i.castSucc ∧ k = i.succ)) :
    Equiv.swap i.castSucc i.succ j < Equiv.swap i.castSucc i.succ k := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff,Fin.lt_def,Fin.coe_castSucc,Fin.val_succ] at * <;> omega

def growthSwap (T : GrowthTableau (n+1)) (i : Fin n) (h : ¬ T.box i.castSucc < T.box i.succ) :
    GrowthTableau (n+1) where
  box := T.box ∘ Equiv.swap i.castSucc i.succ
  inj := T.inj.comp (Equiv.swap _ _).injective
  prior j b hb := by
    let s := Equiv.swap i.castSucc i.succ
    obtain ⟨k,hk,rfl⟩ := T.prior (s j) b hb
    have hn : ¬ (k = i.castSucc ∧ s j = i.succ) := by
      rintro ⟨rfl,he⟩
      change T.box i.castSucc < T.box (s j) at hb
      exact h (he ▸ hb)
    have hl := adjacent_reorder_lt i hk hn
    exact ⟨s k,by simpa [s] using hl,by simp [s]⟩

theorem growthSwap_shape (T : GrowthTableau (n+1)) (i : Fin n) (h) :
    growthShape (growthSwap T i h) = growthShape T := by
  apply YoungDiagram.ext
  ext b
  simp only [growthShape,Finset.mem_image,Finset.mem_univ,true_and,growthSwap,Function.comp_apply]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨Equiv.swap i.castSucc i.succ j,by simpa using hj⟩

theorem growthSwap_axialDistance (T : GrowthTableau (n+1)) (i : Fin n) (h) :
    axialDistance (growthSwap T i h) i = -axialDistance T i := by
  simp [axialDistance,growthSwap]

theorem growthSwap_incomparable (T : GrowthTableau (n+1)) (i : Fin n) (h) :
    ¬ (growthSwap T i h).box i.castSucc < (growthSwap T i h).box i.succ := by
  simp only [growthSwap,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact fun hc => (show i.castSucc < i.succ from Fin.castSucc_lt_succ i).not_gt (growth_order T hc)

theorem growthSwap_invol (T : GrowthTableau (n+1)) (i : Fin n) (h) :
    growthSwap (growthSwap T i h) i (growthSwap_incomparable T i h) = T := by
  apply growth_ext
  simp [growthSwap]

theorem growth_nearby_content (T : GrowthTableau n) {i j : Fin n} (hij : i < j)
    (hgap : j.val ≤ i.val+2) : cellContent (T.box i) ≠ cellContent (T.box j) := by
  intro hc
  have neq := T.inj.ne hij.ne
  obtain hf | hb := content_comparable _ _ hc
  · obtain ⟨r,s,he⟩ : ∃ r s, T.box i = (r,s) := ⟨_,_,rfl⟩
    obtain ⟨u,v,he'⟩ : ∃ u v, T.box j = (u,v) := ⟨_,_,rfl⟩
    rw [he,he'] at hc hf neq
    change (s : ℤ)-r = (v : ℤ)-u at hc
    change r ≤ u ∧ s ≤ v at hf
    have hrs : r < u ∧ s < v := by
      have hh : ¬ (r = u ∧ s = v) := fun he => neq (Prod.ext he.1 he.2)
      omega
    have mid (b : ℕ × ℕ) (hl : (r,s) < b) (hu : b < (u,v)) :
        ∃ k : Fin n, i < k ∧ k < j ∧ T.box k = b := by
      obtain ⟨k,hk,hb⟩ := T.prior j b (he'.symm ▸ hu)
      exact ⟨k,growth_order T (he.symm ▸ hb.symm ▸ hl),hk,hb⟩
    obtain ⟨k,hik,hkj,hk⟩ := mid (r+1,s)
      (Prod.lt_of_lt_of_le (Nat.lt_succ_self _) le_rfl) (Prod.lt_of_le_of_lt hrs.1 hrs.2)
    obtain ⟨l,hil,hlj,hl⟩ := mid (r,s+1)
      (Prod.lt_of_le_of_lt le_rfl (Nat.lt_succ_self _)) (Prod.lt_of_lt_of_le hrs.1 hrs.2)
    have hkl : k = l := by
      simp only [Fin.lt_def] at hik hkj hil hlj
      apply Fin.ext
      omega
    subst l
    have := congrArg Prod.fst (hk.symm.trans hl)
    simp at this
  · exact hij.not_gt (growth_order T (lt_of_le_of_ne hb neq.symm))

end Critical.Gaetz

namespace Critical.Gaetz

abbrev ShapeTableaux (n : ℕ) (Y : YoungDiagram) := {T : GrowthTableau n // growthShape T = Y}

theorem shapeTableaux_finite (n : ℕ) (Y : YoungDiagram) : Finite (ShapeTableaux n Y) := by
  let f (T : ShapeTableaux n Y) (j : Fin n) : Y.cells := ⟨T.val.box j,by
    obtain ⟨T,rfl⟩ := T
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  exact Finite.of_injective f (fun T U h => Subtype.ext (growth_ext (fun j =>
    congrArg Subtype.val (congrFun h j))))

theorem single_growth_cell (Y Z : YoungDiagram) (hle : Y ≤ Z)
    (hc : Z.cells.card = Y.cells.card+1) :
    ∃ b ∉ Y, Z.cells = insert b Y.cells ∧ ∀ a < b, a ∈ Y := by
  classical
  have hh : (Z.cells \ Y.cells).card = 1 := by rw [Finset.card_sdiff_of_subset hle,hc]; omega
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hh
  have hb' : b ∈ Z.cells ∧ b ∉ Y.cells := Finset.mem_sdiff.mp (by rw [hb]; simp)
  have he : Z.cells = insert b Y.cells := by
    ext x
    constructor
    · intro h
      by_cases hy : x ∈ Y.cells
      · exact Finset.mem_insert_of_mem hy
      · have : x ∈ Z.cells \ Y.cells := Finset.mem_sdiff.mpr ⟨h,hy⟩
        rw [hb,Finset.mem_singleton] at this
        exact Finset.mem_insert.mpr (Or.inl this)
    · intro h
      obtain rfl | hy := Finset.mem_insert.mp h
      · exact hb'.1
      · exact hle hy
  refine ⟨b,hb'.2,he,fun a ha => ?_⟩
  have hh : a ∈ Z.cells := Z.isLowerSet ha.le hb'.1
  rw [he,Finset.mem_insert] at hh
  exact hh.resolve_left ha.ne

theorem growthPrefix_le {n : ℕ} (T : GrowthTableau (n+1)) :
    growthShape (growthPrefix T) ≤ growthShape T := by
  change _ ⊆ (growthShape T).cells
  rw [growthShape_prefix]
  exact Finset.subset_insert _ _

/-- Deleting the last label partitions the basis by diagrams one box smaller. -/
noncomputable def cornerBranchEquiv {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1) :
    ShapeTableaux (n+1) Z ≃ Σ Y : {Y : YoungDiagram // Y ≤ Z ∧ Y.cells.card = n}, ShapeTableaux n Y.val := by
  let f (T : ShapeTableaux (n+1) Z) :
      Σ Y : {Y : YoungDiagram // Y ≤ Z ∧ Y.cells.card = n}, ShapeTableaux n Y.val :=
    ⟨⟨growthShape (growthPrefix T.val),(growthPrefix_le T.val).trans_eq T.property,growthShape_card _⟩,
      growthPrefix T.val,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro T U he
    have hp : growthPrefix T.val = growthPrefix U.val := congrArg (fun p => p.2.val) he
    have hf := growth_last_fresh T.val
    have hu := (growthShape_prefix T.val).symm.trans
      ((congrArg YoungDiagram.cells (T.property.trans U.property.symm)).trans (growthShape_prefix U.val))
    rw [← hp] at hu
    have hin := Finset.mem_insert_self (T.val.box (Fin.last n)) (growthShape (growthPrefix T.val)).cells
    rw [hu,Finset.mem_insert] at hin
    apply Subtype.ext
    apply growth_ext
    exact Fin.lastCases (hin.resolve_right hf) (fun j => congrArg (fun t : GrowthTableau n => t.box j) hp)
  · rintro ⟨⟨Y,hy,hn⟩,⟨T,ht⟩⟩
    obtain ⟨b,hb,he,hc⟩ := single_growth_cell Y Z hy (by omega)
    change growthShape T = Y at ht
    subst Y
    let U := growthAppend T b hb hc
    have hp : growthPrefix U = T := growth_ext (fun j => by simp [U,growthPrefix,growthAppend])
    have hu : growthShape U = Z := by
      apply YoungDiagram.ext
      rw [growthShape_prefix,hp,he]
      simp [U,growthAppend]
    refine ⟨⟨U,hu⟩,?_⟩
    apply Sigma.ext (Subtype.ext (congrArg growthShape hp))
    exact (Subtype.heq_iff_coe_eq (fun t => by change growthShape t = growthShape (growthPrefix U) ↔ growthShape t = growthShape T; rw [hp])).mpr hp

end Critical.Gaetz

namespace Critical.Gaetz

open Equiv

def adjacentPerm (n i : ℕ) : Perm (Fin (n+1)) :=
  if hi : i < n then Equiv.swap (Fin.castSucc ⟨i,hi⟩) (Fin.succ ⟨i,hi⟩) else 1

theorem adjacentPerm_laws (n : ℕ) : AdjacentLaws (adjacentPerm n) n := by
  constructor
  · intro i hi
    simp [adjacentPerm,hi]
  · intro i j hij hj
    have hi : i < n := by omega
    simp only [adjacentPerm,dif_pos hi,dif_pos hj]
    apply Perm.Disjoint.commute
    intro a
    by_cases ha : a.val < j
    · right
      apply Equiv.swap_apply_of_ne_of_ne <;> simp only [ne_eq, Fin.ext_iff,
        Fin.coe_castSucc, Fin.val_succ] <;> omega
    · left
      apply Equiv.swap_apply_of_ne_of_ne <;> simp only [ne_eq, Fin.ext_iff,
        Fin.coe_castSucc, Fin.val_succ] <;> omega
  · intro i hj
    have hi : i < n := by omega
    let a : Fin (n+1) := ⟨i,by omega⟩
    let b : Fin (n+1) := ⟨i+1,by omega⟩
    let c : Fin (n+1) := ⟨i+2,by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
    have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b,c] at this; omega
    rw [adjacentPerm,adjacentPerm,dif_pos hi,dif_pos hj]
    change swap a b * swap b c * swap a b = swap b c * swap a b * swap b c
    have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a,c] at this; omega
    apply Equiv.ext
    intro x
    by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = c <;>
      simp_all [Perm.mul_apply,Equiv.swap_apply_def] <;> grind

/-- The graph of this map is generated by paired adjacent transpositions. The normal-form bound
forces the projection of that graph to the symmetric group to be a bijection. -/
theorem symmetric_lift_exists {M : Type} [Monoid M] {n : ℕ} (s : ℕ → M) (h : AdjacentLaws s n) :
    ∃ f : Perm (Fin (n+1)) →* M, ∀ j : Fin n, f (swap j.castSucc j.succ) = s j := by
  classical
  let t (j : ℕ) := (adjacentPerm n j,s j)
  have ht : AdjacentLaws t n := ⟨fun i hi => Prod.ext ((adjacentPerm_laws n).square i hi) (h.square i hi),
    fun i j hij hj => Prod.ext ((adjacentPerm_laws n).far i j hij hj) (h.far i j hij hj),
    fun i hi => Prod.ext ((adjacentPerm_laws n).braid i hi) (h.braid i hi)⟩
  let S := Submonoid.closure (Set.range (fun j : Fin n => t j))
  let p := (MonoidHom.fst _ _).comp S.subtype
  have gen (j : Fin n) : t j ∈ S := Submonoid.subset_closure ⟨j,rfl⟩
  have hp (j : Fin n) : p ⟨t j,gen j⟩ = swap j.castSucc j.succ := by
    change adjacentPerm n j = _
    simp [adjacentPerm,j.isLt]
  have sur : Function.Surjective p := by
    intro g
    apply Submonoid.induction_of_closure_eq_top_left (motive := fun g => ∃ a : S, p a = g) (Perm.mclosure_swap_castSucc_succ n) g
    · exact ⟨1,p.map_one⟩
    · rintro _ ⟨j,rfl⟩ _ ⟨y,rfl⟩
      exact ⟨⟨t j,gen j⟩*y,by rw [map_mul,hp]⟩
  have mem (x : S) : x.val ∈ adjacentForms t n := by
    apply Submonoid.closure_induction_left (motive := fun v _ => v ∈ adjacentForms t n)
      (one_mem_adjacentForms t n) _ x.property
    rintro _ ⟨j,rfl⟩ y _ hy
    exact adjacentForms_stable ht j j.isLt y hy
  let embed (x : S) : adjacentForms t n := ⟨x.val,mem x⟩
  have inj : Function.Injective embed := fun _ _ he => Subtype.ext (congrArg (fun z : adjacentForms t n => z.val) he)
  let _ := Finite.of_injective embed inj
  let _ := Fintype.ofFinite S
  have hcard : Fintype.card S ≤ Fintype.card (Perm (Fin (n+1))) := by
    have bound := Fintype.card_le_of_injective embed inj
    rw [Fintype.card_coe] at bound
    simpa [Fintype.card_perm] using bound.trans (adjacentForms_card t n)
  let e := MulEquiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨sur,le_antisymm hcard (Fintype.card_le_of_surjective p sur)⟩)
  refine ⟨(MonoidHom.snd _ _).comp (S.subtype.comp e.symm.toMonoidHom),fun j => ?_⟩
  change (e.symm (swap j.castSucc j.succ)).val.2 = _
  rw [← hp j]
  exact congrArg (fun x : S => x.val.2) (e.symm_apply_apply ⟨t j,gen j⟩)

end Critical.Gaetz

namespace Critical.Gaetz

variable {I : Type} [DecidableEq I]

noncomputable def wordStep (i j : I) (F : (I → ℤ) → ℂ) (w : I → ℤ) : ℂ :=
  seminormalPair (w i) (w j) (F w) (F (w ∘ Equiv.swap i j))

theorem wordStep_square (i j : I) (F : (I → ℤ) → ℂ) (w : I → ℤ) :
    wordStep i j (wordStep i j F) w = F w := by
  have he : (w ∘ Equiv.swap i j) ∘ Equiv.swap i j = w := by funext a; simp
  simpa only [wordStep,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,he] using
    (seminormal_square (w i) (w j) (F w) (F (w ∘ Equiv.swap i j)))

theorem wordStep_commute (i j k l : I) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (F : (I → ℤ) → ℂ) (w : I → ℤ) :
    wordStep i j (wordStep k l F) w = wordStep k l (wordStep i j F) w := by
  have hc : (w ∘ Equiv.swap i j) ∘ Equiv.swap k l = (w ∘ Equiv.swap k l) ∘ Equiv.swap i j := by
    funext a
    by_cases h : a = i <;> by_cases h' : a = j <;> by_cases h'' : a = k <;> by_cases h''' : a = l <;>
      simp_all [Equiv.swap_apply_def] <;> grind
  simp only [wordStep,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hik hil,
    Equiv.swap_apply_of_ne_of_ne hjk hjl,Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,hc,seminormalPair]
  ring

set_option maxHeartbeats 800000 in
theorem wordStep_braid (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (F : (I → ℤ) → ℂ) (w : I → ℤ) (hxy : w i ≠ w j) (hyz : w j ≠ w k) (hxz : w i ≠ w k) :
    wordStep i j (wordStep j k (wordStep i j F)) w =
      wordStep j k (wordStep i j (wordStep j k F)) w := by
  let v (x y z : ℤ) (a : I) := if a = i then x else if a = j then y else if a = k then z else w a
  have ho : v (w i) (w j) (w k) = w := by funext a; dsimp [v]; split_ifs <;> simp_all
  have hl (x y z : ℤ) : v x y z ∘ Equiv.swap i j = v y x z := by
    funext a
    by_cases ha : a = i <;> by_cases hb : a = j <;> simp_all [v,Equiv.swap_apply_def]
    grind
  have hr (x y z : ℤ) : v x y z ∘ Equiv.swap j k = v x z y := by
    funext a
    by_cases ha : a = i <;> by_cases hb : a = j <;> by_cases hc : a = k <;> simp_all [v,Equiv.swap_apply_def] <;> grind
  have hL (f : (I → ℤ) → ℂ) (x y z : ℤ) : wordStep i j f (v x y z) =
      seminormalLeft (fun a b c => f (v a b c)) x y z := by
    unfold wordStep seminormalLeft
    rw [hl]
    simp [v,hij.symm]
  have hR (f : (I → ℤ) → ℂ) (x y z : ℤ) : wordStep j k f (v x y z) =
      seminormalRight (fun a b c => f (v a b c)) x y z := by
    unfold wordStep seminormalRight
    rw [hr]
    simp [v,hij.symm,hik.symm,hjk.symm]
  conv_lhs => arg 4; rw [← ho]
  conv_rhs => arg 4; rw [← ho]
  simp_rw [hL,hR,hL,hR]
  exact seminormal_braid (fun x y z => F (v x y z)) (w i) (w j) (w k) hxy hyz hxz

end Critical.Gaetz

namespace Critical.Gaetz

abbrev YoungShapes (n : ℕ) := {Y : YoungDiagram // Y.cells.card = n}

theorem cellsOfRows_card (l : List ℕ) : (YoungDiagram.cellsOfRowLens l).card = l.sum := by
  induction l with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a l ih =>
    rw [YoungDiagram.cellsOfRowLens,Finset.card_union_of_disjoint]
    · simp [ih]
    · apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ h1 h2
      obtain ⟨⟨k,z⟩,_,he⟩ := Finset.mem_map.mp h2
      have hh : k+1 = i := congrArg Prod.fst he
      simp at h1
      omega

def partitionShape {n : ℕ} (p : n.Partition) : YoungShapes n := by
  let l := p.parts.sort (· ≥ ·)
  have hs : l.Sorted (· ≥ ·) := Multiset.sort_sorted _ _
  refine ⟨YoungDiagram.ofRowLens l hs,?_⟩
  change (YoungDiagram.cellsOfRowLens l).card = n
  rw [cellsOfRows_card]
  exact (congrArg Multiset.sum (Multiset.sort_eq (· ≥ ·) p.parts)).trans p.parts_sum

theorem partitionShape_injective {n : ℕ} : Function.Injective (partitionShape (n := n)) := by
  intro p q he
  let rows (p : n.Partition) := p.parts.sort (· ≥ ·)
  have hrows (p : n.Partition) : (partitionShape p).val.rowLens = rows p := by
    refine YoungDiagram.rowLens_ofRowLens_eq_self (hw := Multiset.sort_sorted (· ≥ ·) p.parts) (fun x hx => p.parts_pos ?_)
    rw [← Multiset.sort_eq (· ≥ ·) p.parts]
    exact hx
  have hh := congrArg (fun z : YoungShapes n => z.val.rowLens) he
  dsimp only at hh
  rw [hrows,hrows] at hh
  apply Nat.Partition.ext
  simpa only [rows,Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) hh

end Critical.Gaetz

namespace Critical.Gaetz

theorem tableau_nonempty {n : ℕ} (Y : YoungDiagram) (hy : Y.cells.card = n) :
    Nonempty (ShapeTableaux n Y) := by
  classical
  induction n generalizing Y with
  | zero =>
    let T : GrowthTableau 0 := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    refine ⟨⟨T,YoungDiagram.ext ?_⟩⟩
    rw [Finset.card_eq_zero.mp hy]
    simp [growthShape]
  | succ n ih =>
    have hn : Y.cells.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b,hb,hmax⟩ := Y.cells.exists_max_image (fun b => b.1+b.2) hn
    let Z : YoungDiagram := ⟨Y.cells.erase b,by
      intro u v hvu hu
      have hh := Finset.mem_erase.mp hu
      refine Finset.mem_erase.mpr ⟨?_,Y.isLowerSet hvu hh.2⟩
      intro hvb
      subst v
      have hsum : u.1+u.2 ≤ b.1+b.2 := hmax u hh.2
      have h₁ := hvu.1
      have h₂ := hvu.2
      exact hh.1 (Prod.ext (by omega) (by omega))⟩
    have hz : Z.cells.card = n := by
      change (Y.cells.erase b).card = _
      rw [Finset.card_erase_of_mem hb,hy]
      omega
    obtain ⟨T⟩ := ih Z hz
    have hle : Z ≤ Y := fun c (hc : c ∈ Y.cells.erase b) => Finset.mem_of_mem_erase hc
    exact ⟨(cornerBranchEquiv Y hy).symm ⟨⟨Z,hle,hz⟩,T⟩⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {n : ℕ} {Y : YoungDiagram}

def contentWord (T : ShapeTableaux n Y) (j : Fin n) : ℤ := cellContent (T.val.box j)

theorem contentWord_injective : Function.Injective (contentWord (n := n) (Y := Y)) :=
  fun _ _ he => Subtype.ext (growth_content_injective he)

def switchedTableau (i : Fin n) (T : ShapeTableaux (n+1) Y) (h : ¬ T.val.box i.castSucc < T.val.box i.succ) :
    ShapeTableaux (n+1) Y := ⟨growthSwap T.val i h,(growthSwap_shape T.val i h).trans T.property⟩

noncomputable def seminormalGenerator (i : Fin n) :
    Module.End ℂ (ShapeTableaux (n+1) Y → ℂ) := by
  classical
  let w (T : ShapeTableaux (n+1) Y) := contentWord T
  let S (T : ShapeTableaux (n+1) Y) := if h : T.val.box i.castSucc < T.val.box i.succ then T
    else switchedTableau i T h
  exact
    { toFun := fun f T => seminormalPair (w T i.castSucc) (w T i.succ) (f T) (f (S T))
      map_add' := by intro f g; funext T; simp [seminormalPair]; ring
      map_smul' := by intro c f; funext T; simp [seminormalPair]; ring }

theorem generator_content (i : Fin n) (F : (Fin (n+1) → ℤ) → ℂ) :
    seminormalGenerator (Y := Y) i (F ∘ contentWord) =
      wordStep i.castSucc i.succ F ∘ contentWord := by
  classical
  funext T
  change seminormalPair _ _ _ (F (contentWord (if h : T.val.box i.castSucc < T.val.box i.succ then T
    else switchedTableau i T h))) = _
  by_cases h : T.val.box i.castSucc < T.val.box i.succ
  · have hc := axialDistance_cover T.val i h
    have hz : seminormalOff (contentWord T i.castSucc) (contentWord T i.succ) = 0 := by
      unfold seminormalOff
      apply if_pos
      change axialDistance T.val i = 1 ∨ _ = 1
      unfold axialDistance at hc ⊢
      change _ ∨ cellContent (T.val.box i.castSucc) - cellContent (T.val.box i.succ) = 1
      omega
    simp [wordStep,seminormalPair,Function.comp_apply,hz]
  · rw [dif_neg h]
    rfl

theorem seminormalGenerator_square (i : Fin n) :
    seminormalGenerator (Y := Y) i * seminormalGenerator i = 1 := by
  classical
  apply LinearMap.ext
  intro f
  obtain ⟨F,hF⟩ := (contentWord_injective (n := n+1) (Y := Y)).surjective_comp_right (γ := ℂ) f
  subst f
  funext T
  change seminormalGenerator i (seminormalGenerator i (F ∘ contentWord)) T = _
  rw [generator_content,generator_content]
  exact wordStep_square _ _ _ _

theorem seminormalGenerator_distant (i j : Fin n) (h : i.val+1 < j.val) :
    Commute (seminormalGenerator (Y := Y) i) (seminormalGenerator (Y := Y) j) := by
  classical
  apply LinearMap.ext
  intro f
  obtain ⟨F,hF⟩ := (contentWord_injective (n := n+1) (Y := Y)).surjective_comp_right (γ := ℂ) f
  subst f
  funext T
  change seminormalGenerator i (seminormalGenerator j (F ∘ contentWord)) T =
    seminormalGenerator j (seminormalGenerator i (F ∘ contentWord)) T
  rw [generator_content,generator_content,generator_content,generator_content]
  apply wordStep_commute
  all_goals simp only [ne_eq,Fin.ext_iff,Fin.coe_castSucc,Fin.val_succ]; omega

theorem seminormalGenerator_braid (i j : Fin n) (h : i.val+1 = j.val) :
    seminormalGenerator (Y := Y) i * seminormalGenerator j * seminormalGenerator i =
      seminormalGenerator j * seminormalGenerator i * seminormalGenerator j := by
  classical
  apply LinearMap.ext
  intro f
  obtain ⟨F,hF⟩ := (contentWord_injective (n := n+1) (Y := Y)).surjective_comp_right (γ := ℂ) f
  subst f
  funext T
  change seminormalGenerator i (seminormalGenerator j (seminormalGenerator i (F ∘ contentWord))) T =
    seminormalGenerator j (seminormalGenerator i (seminormalGenerator j (F ∘ contentWord))) T
  simp only [generator_content,Function.comp_apply]
  have he : j.castSucc = i.succ := Fin.ext h.symm
  rw [he]
  apply wordStep_braid
  · exact (show i.castSucc < i.succ from Fin.castSucc_lt_succ i).ne
  · exact (show i.succ < j.succ from by change i.val+1 < j.val+1; omega).ne
  · exact (show i.castSucc < j.succ from by change i.val < j.val+1; omega).ne
  all_goals apply growth_nearby_content T.val <;> simp only [Fin.lt_def,Fin.coe_castSucc,Fin.val_succ] <;> omega

end Critical.Gaetz

namespace Critical.Gaetz

open Equiv

noncomputable def youngGenerators (n : ℕ) (Y : YoungDiagram) (j : ℕ) :
    Module.End ℂ (ShapeTableaux (n+1) Y → ℂ) :=
  if h : j < n then seminormalGenerator ⟨j,h⟩ else 1

theorem youngGeneratorLaws (n : ℕ) (Y : YoungDiagram) : AdjacentLaws (youngGenerators n Y) n := by
  constructor
  · intro j hj
    simpa [youngGenerators,hj] using seminormalGenerator_square (Y := Y) (⟨j,hj⟩ : Fin n)
  · intro i j hij hj
    have hi : i < n := by omega
    simpa [youngGenerators,hi,hj] using
      (seminormalGenerator_distant (Y := Y) (⟨i,hi⟩ : Fin n) ⟨j,hj⟩ hij).eq
  · intro i hi
    have hj : i < n := by omega
    simpa [youngGenerators,hj,hi] using
      seminormalGenerator_braid (Y := Y) (⟨i,hj⟩ : Fin n) ⟨i+1,hi⟩ rfl

/-- Young's seminormal action on functions on the finite set of standard tableaux. -/
noncomputable def youngRep (n : ℕ) (Y : YoungDiagram) :
    ComplexRep (Perm (Fin n)) (ShapeTableaux n Y → ℂ) :=
  match n with
  | 0 => 1
  | r+1 => (symmetric_lift_exists (youngGenerators r Y) (youngGeneratorLaws r Y)).choose

theorem youngRep_swap {n : ℕ} (Y : YoungDiagram) (i : Fin n) :
    youngRep (n+1) Y (swap i.castSucc i.succ) = seminormalGenerator i := by
  simpa only [youngRep,youngGenerators,dif_pos i.isLt] using
    (symmetric_lift_exists (youngGenerators n Y) (youngGeneratorLaws n Y)).choose_spec i

end Critical.Gaetz

namespace Critical.Gaetz

variable {n : ℕ} {Y : YoungDiagram}

noncomputable def tableauPositions (T : ShapeTableaux n Y) : Fin n ≃ Y.cells := by
  let f (i : Fin n) : Y.cells := ⟨T.val.box i,by
    obtain ⟨T,rfl⟩ := T
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  apply Equiv.ofBijective f
  constructor
  · intro j k h
    exact T.val.inj (congrArg Subtype.val h)
  · rintro ⟨b,hb⟩
    rw [← T.property] at hb
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
    exact ⟨j,Subtype.ext hj⟩

theorem swap_raises_score (p : Fin (n+1) → Fin (n+1)) (i : Fin n) (h : p i.succ < p i.castSucc) :
    (∑ j, (j.val : ℤ) * (p j).val) <
      ∑ j, (j.val : ℤ) * (p (Equiv.swap i.castSucc i.succ j)).val := by
  classical
  let D (j : Fin (n+1)) : ℤ := j.val * (p (Equiv.swap i.castSucc i.succ j)).val - j.val * (p j).val
  have he : (∑ j, D j) = D i.castSucc + D i.succ := by
    rw [← Finset.sum_subset (Finset.subset_univ {i.castSucc,i.succ}) (f := D)]
    · simp [(show i.castSucc < i.succ from Fin.castSucc_lt_succ i).ne]
    · intro a _ ha
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
      simp [D,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  apply sub_pos.mp
  rw [← Finset.sum_sub_distrib]
  change 0 < ∑ j, D j
  rw [he]
  simp [D]
  change (p i.succ).val < (p i.castSucc).val at h
  nlinarith

theorem tableau_switch_connected {A : Type} (f : ShapeTableaux (n+1) Y → A)
    (hs : ∀ i T h, f (switchedTableau i T h) = f T) (T U : ShapeTableaux (n+1) Y) :
    f T = f U := by
  classical
  let _ := shapeTableaux_finite (n+1) Y
  let _ := Fintype.ofFinite (ShapeTableaux (n+1) Y)
  let p (S : ShapeTableaux (n+1) Y) := (tableauPositions S).trans (tableauPositions U).symm
  let score (S : ShapeTableaux (n+1) Y) := ∑ j, (j.val : ℤ) * ((p S j).val : ℤ)
  let Q := Finset.univ.filter (fun S => f S = f T)
  obtain ⟨S,hS,hmax⟩ := Q.exists_max_image score ⟨T,by simp [Q]⟩
  have hST := (Finset.mem_filter.mp hS).2
  have hb (j : Fin (n+1)) : U.val.box (p S j) = S.val.box j :=
    congrArg Subtype.val ((tableauPositions U).apply_symm_apply ((tableauPositions S) j))
  have hm : StrictMono (p S) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_contra! h
    have hne := (p S).injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ i).ne
    have hl := lt_of_le_of_ne h hne.symm
    have hn : ¬ S.val.box i.castSucc < S.val.box i.succ := by
      rw [← hb,← hb]
      exact fun he => hl.not_gt (growth_order U.val he)
    let W := switchedTableau i S hn
    have hw : W ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs i S hn).trans hST⟩
    have hp (j : Fin (n+1)) : p W j = p S (Equiv.swap i.castSucc i.succ j) := by
      exact congrArg (tableauPositions U).symm (show tableauPositions W j = tableauPositions S (Equiv.swap i.castSucc i.succ j) from Subtype.ext rfl)
    have hlt : score S < score W := by
      simpa only [score,hp] using swap_raises_score (p S) i hl
    exact hlt.not_ge (hmax _ hw)
  have he : S = U := by
    apply Subtype.ext
    apply growth_ext
    intro j
    have hj : p S j = j := le_antisymm (hm.le_id j) (hm.id_le j)
    simpa only [hj] using (hb j).symm
  exact hST.symm.trans (congrArg f he)

end Critical.Gaetz

namespace Critical.Gaetz

open Equiv

abbrev PreviousShape (n : ℕ) (Z : YoungDiagram) := {Y : YoungDiagram // Y ≤ Z ∧ Y.cells.card = n}

noncomputable def addLastCorner {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1)
    (Y : PreviousShape n Z) (T : ShapeTableaux n Y.val) : ShapeTableaux (n+1) Z :=
  (cornerBranchEquiv Z hz).symm ⟨Y,T⟩

theorem addLastCorner_prefix {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1)
    (Y : PreviousShape n Z) (T : ShapeTableaux n Y.val) :
    growthPrefix (addLastCorner Z hz Y T).val = T.val :=
  congrArg (fun p => p.2.val) ((cornerBranchEquiv Z hz).apply_symm_apply ⟨Y,T⟩)

theorem corner_last_unique {n : ℕ} {Z : YoungDiagram} (T U : ShapeTableaux (n+1) Z)
    (hp : growthShape (growthPrefix T.val) = growthShape (growthPrefix U.val)) :
    T.val.box (Fin.last n) = U.val.box (Fin.last n) := by
  have he := (growthShape_prefix T.val).symm.trans
    ((congrArg YoungDiagram.cells (T.property.trans U.property.symm)).trans (growthShape_prefix U.val))
  rw [← hp] at he
  have hin := Finset.mem_insert_self (T.val.box (Fin.last n)) (growthShape (growthPrefix T.val)).cells
  rw [he,Finset.mem_insert] at hin
  exact hin.resolve_right (growth_last_fresh T.val)

theorem addLastCorner_box {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1)
    (Y : PreviousShape n Z) (T : ShapeTableaux n Y.val) (j : Fin n) :
    (addLastCorner Z hz Y T).val.box j.castSucc = T.val.box j :=
  congrArg (fun t : GrowthTableau n => t.box j) (addLastCorner_prefix Z hz Y T)

theorem addLastCorner_switch {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1+1)
    (Y : PreviousShape (n+1) Z) (T : ShapeTableaux (n+1) Y.val) (i : Fin n) (h) :
    ∃ h', switchedTableau i.castSucc (addLastCorner Z hz Y T) h' =
      addLastCorner Z hz Y (switchedTableau i T h) := by
  let U := addLastCorner Z hz Y T
  have key (j : Fin (n+1)) :
      swap i.castSucc.castSucc i.castSucc.succ j.castSucc = (swap i.castSucc i.succ j).castSucc := by
    by_cases h₁ : j = i.castSucc <;> by_cases h₂ : j = i.succ <;> simp_all [swap_apply_def,Fin.ext_iff]
  have h' : ¬ U.val.box i.castSucc.castSucc < U.val.box i.castSucc.succ := by
    change ¬ (addLastCorner Z hz Y T).val.box i.castSucc.castSucc < (addLastCorner Z hz Y T).val.box i.succ.castSucc
    simpa only [addLastCorner_box] using h
  refine ⟨h',Subtype.ext (growth_ext (Fin.lastCases ?_ (fun j => ?_)))⟩
  · have hb := corner_last_unique U (addLastCorner Z hz Y (switchedTableau i T h)) (by
      simp only [U,addLastCorner_prefix,T.property,(switchedTableau i T h).property])
    change U.val.box (swap _ _ (Fin.last (n+1))) = _
    rw [swap_apply_of_ne_of_ne (show Fin.last (n+1) ≠ i.castSucc.castSucc from (Fin.castSucc_ne_last _).symm)
      (show Fin.last (n+1) ≠ i.castSucc.succ from (Fin.castSucc_ne_last i.succ).symm)]
    exact hb
  · change U.val.box (swap _ _ j.castSucc) = _
    rw [key,addLastCorner_box]
    exact (addLastCorner_box Z hz Y (switchedTableau i T h) j).symm

theorem generator_corner {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1+1)
    (Y : PreviousShape (n+1) Z) (i : Fin n) (f : ShapeTableaux (n+1+1) Z → ℂ) :
    (seminormalGenerator i.castSucc f) ∘ addLastCorner Z hz Y =
      seminormalGenerator i (f ∘ addLastCorner Z hz Y) := by
  classical
  funext T
  let U := addLastCorner Z hz Y T
  have hw (j : Fin (n+1)) : contentWord U j.castSucc = contentWord T j :=
    congrArg cellContent (addLastCorner_box Z hz Y T j)
  have he : U.val.box i.castSucc.castSucc < U.val.box i.castSucc.succ ↔ T.val.box i.castSucc < T.val.box i.succ := by
    change (addLastCorner Z hz Y T).val.box i.castSucc.castSucc < (addLastCorner Z hz Y T).val.box i.succ.castSucc ↔ _
    rw [addLastCorner_box,addLastCorner_box]
  by_cases h : T.val.box i.castSucc < T.val.box i.succ
  · change seminormalGenerator i.castSucc f U = _
    simp only [seminormalGenerator,LinearMap.coe_mk,AddHom.coe_mk,dif_pos (he.mpr h),dif_pos h,Function.comp_apply]
    rw [hw,show i.castSucc.succ = i.succ.castSucc from rfl,hw]
  · obtain ⟨hu,hs⟩ := addLastCorner_switch Z hz Y T i h
    change seminormalGenerator i.castSucc f U = _
    change ¬ U.val.box i.castSucc.castSucc < U.val.box i.castSucc.succ at hu
    change switchedTableau i.castSucc U hu = _ at hs
    simp only [seminormalGenerator,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hu,dif_neg h,Function.comp_apply]
    rw [hw,show i.castSucc.succ = i.succ.castSucc from rfl,hw,hs]

theorem permIncl_swap {n : ℕ} (i : Fin n) :
    permIncl (n+1) (swap i.castSucc i.succ) = swap i.castSucc.castSucc i.castSucc.succ := by
  apply Equiv.ext
  intro j
  induction j using Fin.lastCases with
  | last => simp [permIncl,extendPerm,swap_apply_def,Fin.ext_iff,show n+1 ≠ i.val by omega,show n ≠ i.val by omega]
  | cast j =>
    by_cases h₁ : j = i.castSucc <;> by_cases h₂ : j = i.succ <;>
      simp_all [permIncl,extendPerm,swap_apply_def,Fin.ext_iff]

theorem youngRep_corner {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1)
    (Y : PreviousShape n Z) (g : Perm (Fin n)) (f : ShapeTableaux (n+1) Z → ℂ) :
    (youngRep (n+1) Z (permIncl n g) f) ∘ addLastCorner Z hz Y =
      youngRep n Y.val g (f ∘ addLastCorner Z hz Y) := by
  cases n with
  | zero =>
    rw [Subsingleton.elim g 1]
    simp
  | succ n =>
    revert f
    apply Submonoid.induction_of_closure_eq_top_left (motive := fun g => ∀ f,
      (youngRep _ Z (permIncl _ g) f) ∘ addLastCorner Z hz Y =
      youngRep _ Y.val g (f ∘ addLastCorner Z hz Y)) (Perm.mclosure_swap_castSucc_succ n) g
    · simp
    · rintro _ ⟨i,rfl⟩ p ih f
      simp only [map_mul,Module.End.mul_apply,permIncl_swap,youngRep_swap,generator_corner,ih]

end Critical.Gaetz

namespace Critical.Gaetz

open Equiv

def youngMurphy {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : ComplexRep (Perm (Fin (n+1))) V) : ℕ → Module.End ℂ V
  | 0 => 0
  | j+1 => ρ (adjacentPerm n j) * youngMurphy ρ j * ρ (adjacentPerm n j) + ρ (adjacentPerm n j)

theorem seminormal_murphy_step (x y : ℤ) (h : x ≠ y) (u v : ℂ) :
    seminormalPair x y (x * seminormalPair x y u v) (y * seminormalPair y x v u) +
      seminormalPair x y u v = y*u := by
  have he : ((y : ℂ)-x) * seminormalDiag x y = 1 :=
    mul_inv_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast h.symm))
  unfold seminormalPair
  rw [seminormalDiag_flip x y]
  linear_combination (y : ℂ) * u * seminormalOff_flip x y -
    (u * seminormalDiag x y + v * seminormalOff x y) * he

theorem contentWord_first {n : ℕ} {Y : YoungDiagram} (T : ShapeTableaux (n+1) Y) :
    contentWord T 0 = 0 := by
  have hb : T.val.box 0 = (0,0) := by
    by_contra he
    have hl : (0,0) < T.val.box 0 := lt_of_le_of_ne (by exact ⟨Nat.zero_le _,Nat.zero_le _⟩) (Ne.symm he)
    obtain ⟨j,hj,_⟩ := T.val.prior 0 _ hl
    exact (Fin.not_lt_zero j) hj
  simp [contentWord,hb,cellContent]

theorem youngMurphy_diagonal {n : ℕ} (Y : YoungDiagram) (k : Fin (n+1))
    (f : ShapeTableaux (n+1) Y → ℂ) (T : ShapeTableaux (n+1) Y) :
    youngMurphy (youngRep (n+1) Y) k.val f T = contentWord T k * f T := by
  induction k using Fin.induction generalizing f T with
  | zero => simp [youngMurphy,contentWord_first]
  | succ i ih =>
    classical
    let s := seminormalGenerator (Y := Y) i
    have hs : youngRep (n+1) Y (adjacentPerm n i) = s := by
      simp [s,adjacentPerm,i.isLt,youngRep_swap]
    change (youngRep (n+1) Y (adjacentPerm n i)
      (youngMurphy (youngRep (n+1) Y) i.val (youngRep (n+1) Y (adjacentPerm n i) f))) T +
      youngRep (n+1) Y (adjacentPerm n i) f T = _
    rw [hs]
    have hi : youngMurphy (youngRep (n+1) Y) i.val (s f) =
        fun U => (contentWord U i.castSucc : ℂ) * (s f) U := funext (fun U => ih (s f) U)
    rw [hi]
    obtain ⟨F,rfl⟩ := (contentWord_injective (n := n+1) (Y := Y)).surjective_comp_right (γ := ℂ) f
    dsimp only [s]
    rw [generator_content]
    let A (w : Fin (n+1) → ℤ) : ℂ := w i.castSucc * wordStep i.castSucc i.succ F w
    change seminormalGenerator i (A ∘ contentWord) T + _ = _
    rw [generator_content]
    let w := contentWord T
    have hsw : (w ∘ swap i.castSucc i.succ) ∘ swap i.castSucc i.succ = w := by funext a; simp
    have hn : w i.castSucc ≠ w i.succ := growth_nearby_content T.val (Fin.castSucc_lt_succ i) (by simp)
    change wordStep i.castSucc i.succ A w + wordStep i.castSucc i.succ F w = _
    simp only [wordStep,A,Function.comp_apply,swap_apply_left,swap_apply_right,hsw]
    exact seminormal_murphy_step _ _ hn _ _

end Critical.Gaetz

namespace Critical.Gaetz

open Equiv
open scoped Classical

variable {n : ℕ}

theorem murphy_intertwine {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : ComplexRep (Perm (Fin (n+1))) V} {σ : ComplexRep (Perm (Fin (n+1))) W}
    (L : ρ.IntertwiningMap σ) (k : ℕ) (v : V) :
    L (youngMurphy ρ k v) = youngMurphy σ k (L v) := by
  induction k generalizing v with
  | zero => simp [youngMurphy]
  | succ k ih =>
    change L (ρ _ (youngMurphy ρ k (ρ _ v)) + ρ _ v) = σ _ (youngMurphy σ k (σ _ (L v))) + σ _ (L v)
    rw [map_add,L.isIntertwining,ih,L.isIntertwining]

theorem tableau_coefficient {Y Z : YoungDiagram}
    (L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Z))
    (T : ShapeTableaux (n+1) Y) (U : ShapeTableaux (n+1) Z)
    (h : L (Pi.single T 1) U ≠ 0) : T.val = U.val := by
  classical
  apply growth_content_injective
  funext k
  let e : ShapeTableaux (n+1) Y → ℂ := Pi.single T 1
  have he : youngMurphy (youngRep (n+1) Y) k.val e = (contentWord T k : ℂ) • e := by
    funext S
    rw [youngMurphy_diagonal]
    by_cases hs : S = T
    · subst S; rfl
    · simp [e,Pi.single_eq_of_ne hs]
  have hh := congrFun (murphy_intertwine L k.val e) U
  rw [he,map_smul,youngMurphy_diagonal,Pi.smul_apply,smul_eq_mul] at hh
  exact_mod_cast mul_right_cancel₀ h hh

theorem tableau_diagonal_form {Y : YoungDiagram}
    (L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Y))
    (f : ShapeTableaux (n+1) Y → ℂ) (U : ShapeTableaux (n+1) Y) :
    L f U = L (Pi.single U 1) U * f U := by
  classical
  let _ := shapeTableaux_finite (n+1) Y
  let _ := Fintype.ofFinite (ShapeTableaux (n+1) Y)
  have he : f = ∑ T, f T • Pi.single T (1 : ℂ) := by
    funext S
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single U]
  · exact mul_comm _ _
  · intro T _ hT
    have hz : L (Pi.single T 1) U = 0 := by
      by_contra hn
      exact hT (Subtype.ext (tableau_coefficient L T U hn))
    rw [hz,mul_zero]
  · simp

theorem tableau_intertwiner_zero {Y Z : YoungDiagram} (h : Y ≠ Z)
    (L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Z)) : L = 0 := by
  classical
  let _ := shapeTableaux_finite (n+1) Y
  let _ := Fintype.ofFinite (ShapeTableaux (n+1) Y)
  apply ComplexRep.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  funext U
  change L f U = 0
  have he : f = ∑ T, f T • Pi.single T (1 : ℂ) := by
    funext S
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  rw [he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro T _
  have hz : L (Pi.single T 1) U = 0 := by
    by_contra hn
    exact h (T.property.symm.trans ((congrArg growthShape (tableau_coefficient L T U hn)).trans U.property))
  simp [hz]

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical
variable {n : ℕ} {Y : YoungDiagram}

theorem generator_switched (i : Fin n) (T : ShapeTableaux (n+1) Y) (h)
    (f : ShapeTableaux (n+1) Y → ℂ) :
    seminormalGenerator i f T = seminormalPair (contentWord T i.castSucc) (contentWord T i.succ)
      (f T) (f (switchedTableau i T h)) := by
  classical
  simp [seminormalGenerator,h]

theorem switch_coeff_ne_zero (i : Fin n) (T : ShapeTableaux (n+1) Y)
    (h : ¬ T.val.box i.castSucc < T.val.box i.succ) :
    seminormalOff (contentWord T i.castSucc) (contentWord T i.succ) ≠ 0 := by
  let x := contentWord T i.castSucc
  let y := contentWord T i.succ
  have hh : y-x ≤ -2 ∨ 2 ≤ y-x := axialDistance_incomparable T.val i h
  have hn : (y : ℂ)-x ≠ 0 := by exact_mod_cast (show y-x ≠ 0 by omega)
  change seminormalOff x y ≠ 0
  rw [seminormalOff,if_neg (show ¬(y-x=1 ∨ x-y=1) by omega)]
  unfold seminormalDiag
  intro he
  field_simp at he
  have he' : (y : ℂ)-x = -1 := by linear_combination he
  exact (show y-x ≠ -1 by omega) (by exact_mod_cast he')

theorem tableau_end_scalar (L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Y))
    (T₀ : ShapeTableaux (n+1) Y) : ∃ c : ℂ, c • (1 : (youngRep (n+1) Y).IntertwiningMap _) = L := by
  classical
  let D (T : ShapeTableaux (n+1) Y) := L (Pi.single T 1) T
  have hs (i : Fin n) (T : ShapeTableaux (n+1) Y) (h) : D (switchedTableau i T h) = D T := by
    let U := switchedTableau i T h
    let e : ShapeTableaux (n+1) Y → ℂ := Pi.single U 1
    have hu : T ≠ U := by
      intro he
      have hh := congrArg (fun S : ShapeTableaux (n+1) Y => S.val.box i.castSucc) he
      change T.val.box i.castSucc = T.val.box (Equiv.swap i.castSucc i.succ i.castSucc) at hh
      rw [Equiv.swap_apply_left] at hh
      exact (show i.castSucc < i.succ from Fin.castSucc_lt_succ i).ne (T.val.inj hh)
    have he := congrFun (L.isIntertwining (Equiv.swap i.castSucc i.succ) e) T
    rw [youngRep_swap,tableau_diagonal_form L _ T,generator_switched i T h,generator_switched i T h,
      tableau_diagonal_form L e T,tableau_diagonal_form L e U] at he
    have ht : e T = 0 := Pi.single_eq_of_ne hu _
    have hv : e U = 1 := Pi.single_eq_same _ _
    change D T * seminormalPair _ _ (e T) (e U) = seminormalPair _ _ (D T * e T) (D U * e U) at he
    simp only [seminormalPair,ht,hv,mul_zero,zero_add,mul_one] at he
    exact (mul_left_cancel₀ (switch_coeff_ne_zero i T h) (he.symm.trans (mul_comm _ _)))
  refine ⟨D T₀,?_⟩
  apply ComplexRep.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  funext U
  change D T₀ * f U = L f U
  rw [tableau_diagonal_form]
  change D T₀ * f U = D U * f U
  rw [tableau_switch_connected D hs T₀ U]

theorem youngRep_irreducible (n : ℕ) (Y : YoungDiagram) (hy : Y.cells.card = n) :
    (youngRep n Y).IsIrreducible := by
  classical
  let _ := shapeTableaux_finite n Y
  let _ := Fintype.ofFinite (ShapeTableaux n Y)
  obtain ⟨T⟩ := tableau_nonempty Y hy
  let _ : Nonempty (ShapeTableaux n Y) := ⟨T⟩
  apply simple_of_end_one
  cases n with
  | zero =>
    let _ : Subsingleton (ShapeTableaux 0 Y) := ⟨fun _ _ => Subtype.ext (growth_ext (fun j => Fin.elim0 j))⟩
    apply (norm_iff_end_one _).mp
    have hc (g : Equiv.Perm (Fin 0)) : (youngRep 0 Y).character g = 1 := by
      rw [Subsingleton.elim g 1,ComplexRep.char_one]
      simp [Fintype.card_eq_one_iff.mpr ⟨T,fun _ => Subsingleton.elim _ _⟩]
    simp [hc]
  | succ n =>
    have hn : (1 : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Y)) ≠ 0 := by
      intro he
      exact one_ne_zero (α := ℂ) (congrArg (fun L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Y) =>
        L (fun _ => 1) T) he)
    exact (finrank_eq_one_iff_of_nonzero' _ hn).mpr
      (fun L => tableau_end_scalar L T)

end Critical.Gaetz

namespace Critical.Gaetz

noncomputable def youngCharacter {n : ℕ} (Y : YoungShapes n) : IrreducibleCharacter (Equiv.Perm (Fin n)) := by
  let _ := shapeTableaux_finite n Y.val
  let _ := youngRep_irreducible n Y.val Y.property
  exact packIrrep (youngRep n Y.val)

theorem youngCharacter_injective (n : ℕ) : Function.Injective (youngCharacter (n := n)) := by
  classical
  intro Y Z he
  apply Subtype.ext
  cases n with
  | zero =>
    exact YoungDiagram.ext ((Finset.card_eq_zero.mp Y.property).trans (Finset.card_eq_zero.mp Z.property).symm)
  | succ n =>
    by_contra hn
    let _ := shapeTableaux_finite (n+1) Y.val
    let _ := shapeTableaux_finite (n+1) Z.val
    let _ := youngRep_irreducible (n+1) Y.val Y.property
    let _ := youngRep_irreducible (n+1) Z.val Z.property
    obtain ⟨e⟩ := (irrep_chars_iff (youngRep _ Y.val) (youngRep _ Z.val)).mp (congrArg Subtype.val he)
    have hz := tableau_intertwiner_zero hn e.toIntertwiningMap
    obtain ⟨T⟩ := tableau_nonempty Y.val Y.property
    have hh : e (fun _ => 1) = e 0 :=
      (congrArg (fun L : (youngRep _ Y.val).IntertwiningMap (youngRep _ Z.val) => L (fun _ => 1)) hz).trans
        (map_zero e.toLinearEquiv).symm
    exact one_ne_zero (α := ℂ) (congrFun (e.toLinearEquiv.injective hh) T)

theorem youngCharacter_surjective (n : ℕ) : Function.Surjective (youngCharacter (n := n)) := by
  classical
  let _ := finite_characters (Equiv.Perm (Fin n))
  let _ := Fintype.ofFinite (IrreducibleCharacter (Equiv.Perm (Fin n)))
  let _ := Finite.of_injective _ (youngCharacter_injective n)
  let _ := Fintype.ofFinite (YoungShapes n)
  let I := (Fintype.card (Fin n)).Partition
  let index (g : Equiv.Perm (Fin n)) : I := g.partition
  have hc := irreducible_card_le_classes index (fun _ _ => Equiv.Perm.partition_eq_of_isConj.mpr)
  rw [Nat.card_eq_fintype_card] at hc
  have bound : Fintype.card (IrreducibleCharacter (Equiv.Perm (Fin n))) ≤ Fintype.card n.Partition := by
    simpa [I] using hc
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨youngCharacter_injective n,?_⟩).surjective
  exact le_antisymm (Fintype.card_le_of_injective _ (youngCharacter_injective n))
    (bound.trans (Fintype.card_le_of_injective _ partitionShape_injective))

noncomputable def youngCharacterEquiv (n : ℕ) :
    YoungShapes n ≃ IrreducibleCharacter (Equiv.Perm (Fin n)) :=
  Equiv.ofBijective youngCharacter ⟨youngCharacter_injective n,youngCharacter_surjective n⟩

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

theorem finite_youngShapes (n : ℕ) : Finite (YoungShapes n) := by
  let _ := finite_characters (Equiv.Perm (Fin n))
  exact Finite.of_injective _ (youngCharacter_injective n)

theorem finite_previousShapes (n : ℕ) (Z : YoungDiagram) : Finite (PreviousShape n Z) := by
  let _ := finite_youngShapes n
  let f (Y : PreviousShape n Z) : YoungShapes n := ⟨Y.val,Y.property.2⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : YoungShapes n => z.val) h))

theorem trace_on_functions {I : Type} [Fintype I] [DecidableEq I] (L : Module.End ℂ (I → ℂ)) :
    LinearMap.trace ℂ _ L = ∑ t : I, L (Pi.single t 1) t := by
  classical
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℂ I)]
  simp [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  have hv : (fun j : I => if j = i then (1 : ℂ) else 0) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  rw [hv]

theorem young_character_restrict {n : ℕ} (Z : YoungShapes (n+1)) [Fintype (PreviousShape n Z.val)]
    (g : Equiv.Perm (Fin n)) :
    (youngCharacter Z).val (permIncl n g) =
      ∑ Y : PreviousShape n Z.val, (youngCharacter (⟨Y.val,Y.property.2⟩ : YoungShapes n)).val g := by
  classical
  let _ := shapeTableaux_finite (n+1) Z.val
  let _ := Fintype.ofFinite (ShapeTableaux (n+1) Z.val)
  let _ (Y : PreviousShape n Z.val) := shapeTableaux_finite n Y.val
  let _ (Y : PreviousShape n Z.val) := Fintype.ofFinite (ShapeTableaux n Y.val)
  let e := cornerBranchEquiv Z.val Z.property
  have he (Y : PreviousShape n Z.val) (T : ShapeTableaux n Y.val) :
      Pi.single (e.symm ⟨Y,T⟩) (1 : ℂ) ∘ addLastCorner Z.val Z.property Y = Pi.single T 1 := by
    funext U
    have hh : e.symm ⟨Y,U⟩ = e.symm ⟨Y,T⟩ ↔ U = T := by simp
    by_cases h : U = T
    · subst U; simp [addLastCorner,e]
    · change (Pi.single (e.symm ⟨Y,T⟩) 1 : ShapeTableaux (n+1) Z.val → ℂ) (e.symm ⟨Y,U⟩) =
        (Pi.single T 1 : ShapeTableaux n Y.val → ℂ) U
      rw [Pi.single_eq_of_ne (fun he => h (hh.mp he)),Pi.single_eq_of_ne h]
  change LinearMap.trace ℂ _ _ = ∑ Y : PreviousShape n Z.val, LinearMap.trace ℂ _ _
  rw [trace_on_functions]
  let F (t : ShapeTableaux (n+1) Z.val) := youngRep _ Z.val (permIncl n g) (Pi.single t 1) t
  change (∑ t, F t) = _
  refine (Equiv.sum_comp e.symm F).symm.trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro Y _
  rw [trace_on_functions]
  apply Finset.sum_congr rfl
  intro T _
  have hh := congrFun (youngRep_corner Z.val Z.property Y g (Pi.single (e.symm ⟨Y,T⟩) 1)) T
  rw [he] at hh
  exact hh

/-- Young's branching rule for the natural inclusions of the symmetric groups. -/
theorem symmetric_branching {n : ℕ} (Y : YoungShapes n) (Z : YoungShapes (n+1)) :
    branching (permIncl n) (youngCharacter Y) (youngCharacter Z) =
      if Y.val ≤ Z.val then 1 else 0 := by
  classical
  let _ := finite_previousShapes n Z.val
  let _ := Fintype.ofFinite (PreviousShape n Z.val)
  unfold branching
  simp_rw [char_inverse,young_character_restrict,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi (A : PreviousShape n Z.val) :
      (∑ g, (youngCharacter Y).val g⁻¹ *
        (youngCharacter (⟨A.val,A.property.2⟩ : YoungShapes n)).val g) =
      if A.val = Y.val then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) else 0 := by
    let χ := youngCharacter (⟨A.val,A.property.2⟩ : YoungShapes n)
    calc
      _ = ∑ g, χ.val g * (youngCharacter Y).val g⁻¹ := Finset.sum_congr rfl (fun g _ => mul_comm _ _)
      _ = _ := ?_
    rw [character_orthogonal_sum]
    congr 1
    exact propext ((youngCharacter_injective n).eq_iff.trans Subtype.ext_iff)
  simp_rw [hi]
  by_cases h : Y.val ≤ Z.val
  · let A : PreviousShape n Z.val := ⟨Y.val,h,Y.property⟩
    rw [Finset.sum_eq_single A,if_pos rfl,if_pos h,div_self (by exact_mod_cast Fintype.card_ne_zero)]
    · intro B _ hn
      exact if_neg (fun he => hn (Subtype.ext he))
    · simp
  · have hn (A : PreviousShape n Z.val) : A.val ≠ Y.val := fun he => h (he ▸ A.property.1)
    simp [hn,h]

end Critical.Gaetz
