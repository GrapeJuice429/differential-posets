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
import TowerUyarTableaux
import TowerUyarMackey
import Mathlib.Data.Nat.Choose.Multinomial

open Critical

namespace Critical.Gaetz

open Equiv

def colorStabilizer (H : Type) [Group H] {n : ℕ} {C : Type} (col : Fin n → C) : Subgroup (Wreath H n) where
  carrier := {g | ∀ j, col (g.right j) = col j}
  one_mem' := fun _ => rfl
  mul_mem' {a b} ha hb j := (ha (b.right j)).trans (hb j)
  inv_mem' {a} ha j := by simpa using (ha (a.right.symm j)).symm

theorem permIncl_range (n : ℕ) (p : Perm (Fin (n+1))) (h : p (Fin.last n) = Fin.last n) :
    ∃ π, permIncl n π = p := by
  let e := finSuccAboveEquiv (Fin.last n)
  have he (j : Fin n) : (e j).val = j.castSucc := by simp [e,finSuccAboveEquiv_apply]
  have hiff (x : Fin (n+1)) : p x ≠ Fin.last n ↔ x ≠ Fin.last n := by
    conv_lhs => rw [← h]
    exact p.injective.ne_iff
  let q := p.subtypePerm (p := fun j => j ≠ Fin.last n) hiff
  let π := e.symm.permCongr q
  refine ⟨π,Equiv.ext (fun j => ?_)⟩
  refine Fin.lastCases (by simpa [permIncl,extendPerm] using h.symm) (fun k => ?_) j
  change Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n) (fun i => (π i).castSucc) k.castSucc = p k.castSucc
  rw [Fin.lastCases_castSucc,← he,← he]
  exact congrArg Subtype.val (e.apply_symm_apply (q (e k)))

theorem color_coset_iff (H : Type) [Group H] {n : ℕ} {C : Type} (col : Fin (n+1) → C)
    (a b : Wreath H (n+1)) :
    b ∈ DoubleCoset.doubleCoset a (stdIncl H n).range (colorStabilizer H col) ↔
      col (a.right.symm (Fin.last n)) = col (b.right.symm (Fin.last n)) := by
  classical
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨_,⟨l,rfl⟩,k,hk,rfl⟩
    change col _ = col (k.right.symm (a.right.symm ((extendPerm l.right).symm (Fin.last n))))
    have he : (extendPerm l.right).symm (Fin.last n) = Fin.last n := by simp [extendPerm]
    rw [he]
    simpa using (hk (k.right.symm (a.right.symm (Fin.last n))))
  · intro hc
    let x := a.right.symm (Fin.last n)
    let y := b.right.symm (Fin.last n)
    let s := swap x y
    let p : Perm (Fin (n+1)) := b.right * s * a.right⁻¹
    have hp : p (Fin.last n) = Fin.last n := by
      change b.right (s x) = Fin.last n
      simp [s,y]
    obtain ⟨π,hπ⟩ := permIncl_range n p hp
    let l := stdIncl H n (SemidirectProduct.inr π)
    have hl : l.right = p := hπ
    let k := a⁻¹ * l⁻¹ * b
    have hk : k.right = s := by
      change a.right⁻¹ * l.right⁻¹ * b.right = s
      rw [hl]
      dsimp [p]
      simp [mul_assoc,s]
    refine ⟨l,⟨_,rfl⟩,k,?_,by dsimp [k]; group⟩
    intro j
    rw [hk]
    by_cases h : j = x
    · simpa only [h,s,swap_apply_left] using hc.symm
    by_cases h' : j = y
    · simpa only [h',s,swap_apply_right] using hc
    rw [show s j = j from swap_apply_of_ne_of_ne h h']

theorem color_intersection (H : Type) [Group H] {n : ℕ} {C : Type} (col : Fin (n+1) → C)
    (a : Wreath H (n+1)) (v : Wreath H n) :
    a⁻¹ * stdIncl H n v * a ∈ colorStabilizer H col ↔
      v ∈ colorStabilizer H (fun j : Fin n => col (a.right.symm j.castSucc)) := by
  change (∀ z, col (a.right.symm ((extendPerm v.right) (a.right z))) = col z) ↔ _
  constructor
  · intro h j
    simpa [extendPerm] using h (a.right.symm j.castSucc)
  · intro h z
    obtain ⟨y,rfl⟩ := a.right.symm.surjective z
    rw [a.right.apply_symm_apply]
    refine Fin.lastCases ?_ (fun j => ?_) y
    · simp [extendPerm]
    · simpa [extendPerm] using h j

/-- The nonempty colors index the actual double cosets used in the Mackey restriction. -/
noncomputable def colorDoubleCosets (H : Type) [Group H] {n : ℕ} {C : Type} (col : Fin (n+1) → C) :
    DoubleCoset.Quotient (G := Wreath H (n+1)) (stdIncl H n).range (colorStabilizer H col) ≃ Set.range col := by
  classical
  let f (g : Wreath H (n+1)) : Set.range col := ⟨col (g.right.symm (Fin.last n)),_,rfl⟩
  let F : DoubleCoset.Quotient (G := Wreath H (n+1)) (stdIncl H n).range (colorStabilizer H col) → Set.range col :=
    Quotient.lift f (fun a b h => Subtype.ext ((color_coset_iff H col a b).mp
      (DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.rel_iff.mp h))))
  apply Equiv.ofBijective F
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ g =>
      induction b using Quotient.inductionOn with
      | _ h =>
        intro he
        exact Quotient.sound (DoubleCoset.rel_iff.mpr (DoubleCoset.mem_doubleCoset.mp
          ((color_coset_iff _ _ _ _).mpr (congrArg Subtype.val he))))
  · rintro ⟨_,j,rfl⟩
    refine ⟨Quotient.mk _ (SemidirectProduct.inr (swap (Fin.last n) j)),Subtype.ext ?_⟩
    change col ((swap (Fin.last n) j).symm (Fin.last n)) = col j
    simp

end Critical.Gaetz

namespace Critical.Gaetz

section
variable {H : Type} [Group H] {C : Type} {n : ℕ}
    (d : C → ℕ) (R : ∀ c, H →* Matrix.GeneralLinearGroup (Fin (d c)) ℂ)
    (col : Fin n → C)

abbrev ColorBasis := (j : Fin n) → Fin (d (col j))

/-- The basis permutation induced by a color-preserving permutation of positions. -/
def colorBasisPerm (g : colorStabilizer H col) : Equiv.Perm (ColorBasis d col) where
  toFun x j := Fin.cast (congrArg d ((g.property (g.val.right.symm j)).symm.trans
    (congrArg col (g.val.right.apply_symm_apply j))) ) (x (g.val.right.symm j))
  invFun x j := Fin.cast (congrArg d (g.property j)) (x (g.val.right j))
  left_inv x := by
    funext j
    exact Fin.ext (congrArg (fun k => (x k).val) (g.val.right.symm_apply_apply j))
  right_inv x := by
    funext j
    exact Fin.ext (congrArg (fun k => (x k).val) (g.val.right.apply_symm_apply j))

theorem colorBasisPerm_mul (a b : colorStabilizer H col) (x : ColorBasis d col) :
    colorBasisPerm d col (a*b) x = colorBasisPerm d col a (colorBasisPerm d col b x) := by
  funext j
  apply Fin.ext
  rfl

noncomputable def tensorEntry (h : Fin n → H) (x y : ColorBasis d col) : ℂ :=
  ∏ j, (↑(R (col j) (h j)) : Matrix _ _ ℂ) (x j) (y j)

theorem tensorEntry_one (x y : ColorBasis d col) :
    tensorEntry d R col 1 x y = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [tensorEntry]
  · have hn : ∃ j, x j ≠ y j := by simpa only [funext_iff,not_forall] using h
    obtain ⟨j,hj⟩ := hn
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem tensorEntry_mul (a b : Fin n → H) (x y : ColorBasis d col) :
    tensorEntry d R col (a*b) x y =
      ∑ z : ColorBasis d col, tensorEntry d R col a x z * tensorEntry d R col b z y := by
  classical
  simp only [tensorEntry,Pi.mul_apply,map_mul,Units.val_mul,Matrix.mul_apply,
    Fintype.prod_sum,Finset.prod_mul_distrib]

theorem tensorEntry_perm (g : colorStabilizer H col) (a : Fin n → H) (x y : ColorBasis d col) :
    tensorEntry d R col (wreathAction H n g.val.right a)
      (colorBasisPerm d col g x) (colorBasisPerm d col g y) = tensorEntry d R col a x y := by
  classical
  unfold tensorEntry
  rw [← Equiv.prod_comp g.val.right (fun j => (↑(R (col j) ((wreathAction H n g.val.right a) j)) :
    Matrix _ _ ℂ) (colorBasisPerm d col g x j) (colorBasisPerm d col g y j))]
  apply Finset.prod_congr rfl
  intro j _
  have aux {c e : C} (he : c = e) (h : H) (u v : Fin (d c)) :
      (↑(R e h) : Matrix _ _ ℂ) (Fin.cast (congrArg d he) u) (Fin.cast (congrArg d he) v) =
        (↑(R c h) : Matrix _ _ ℂ) u v := by subst e; rfl
  have hb (u : ColorBasis d col) : colorBasisPerm d col g u (g.val.right j) =
      Fin.cast (congrArg d (g.property j).symm) (u j) :=
    Fin.ext (congrArg (fun k => (u k).val) (g.val.right.symm_apply_apply j))
  change (↑(R (col (g.val.right j)) (a (g.val.right.symm (g.val.right j)))) :
    Matrix (Fin (d (col (g.val.right j)))) (Fin (d (col (g.val.right j)))) ℂ)
      (colorBasisPerm d col g x (g.val.right j)) (colorBasisPerm d col g y (g.val.right j)) = _
  rw [g.val.right.symm_apply_apply,hb,hb]
  exact aux (g.property j).symm (a j) (x j) (y j)

/-- Tensor-coordinate action extended to the full color stabilizer. -/
noncomputable def colorExtension : colorStabilizer H col →* Matrix (ColorBasis d col) (ColorBasis d col) ℂ where
  toFun g x y := tensorEntry d R col g.val.left x (colorBasisPerm d col g y)
  map_one' := by
    ext x y
    change tensorEntry d R col 1 x y = _
    rw [tensorEntry_one,Matrix.one_apply]
  map_mul' a b := by
    ext x y
    change tensorEntry d R col (a.val.left * wreathAction H n a.val.right b.val.left)
      x (colorBasisPerm d col (a*b) y) =
        ∑ z : ColorBasis d col, tensorEntry d R col a.val.left x (colorBasisPerm d col a z) *
          tensorEntry d R col b.val.left z (colorBasisPerm d col b y)
    rw [tensorEntry_mul,colorBasisPerm_mul]
    rw [← Equiv.sum_comp (colorBasisPerm d col a) (fun z => tensorEntry d R col a.val.left x z *
      tensorEntry d R col (wreathAction H n a.val.right b.val.left) z
        (colorBasisPerm d col a (colorBasisPerm d col b y)))]
    simp only [tensorEntry_perm]

def baseToColor : (Fin n → H) →* colorStabilizer H col :=
  SemidirectProduct.inl.codRestrict _ (fun _ _ => rfl)

noncomputable def tensorColorRep : ComplexRep (Fin n → H) (ColorBasis d col → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp
    ((colorExtension d R col).comp (baseToColor col))

theorem tensorColor_character (h : Fin n → H) : (tensorColorRep d R col).character h =
    ∏ j, Matrix.trace (↑(R (col j) (h j)) : Matrix (Fin (d (col j))) (Fin (d (col j))) ℂ) := by
  change LinearMap.trace ℂ _ (Matrix.toLin' _) = _
  rw [Matrix.trace_toLin'_eq]
  change (∑ x : ColorBasis d col, ∏ j, (↑(R (col j) (h j)) : Matrix _ _ ℂ) (x j) (x j)) = _
  exact (Fintype.prod_sum (fun j (i : Fin (d (col j))) =>
    (↑(R (col j) (h j)) : Matrix _ _ ℂ) i i)).symm

end
end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] [Fintype H] {n : ℕ}

noncomputable def tensorCharacter (col : Fin n → IrreducibleCharacter H) :
    IrreducibleCharacter (Fin n → H) := by
  classical
  refine ⟨fun h => ∏ j, (col j).val (h j),?_,?_⟩
  · choose d R hR using fun c : IrreducibleCharacter H => c.property.1
    let ρ := tensorColorRep d R col
    refine ⟨_,basedMatrix ρ,fun h => ?_⟩
    rw [based_trace,tensorColor_character]
    exact Finset.prod_congr rfl (fun j _ => hR _ _)
  · simp only [map_prod]
    rw [← Fintype.prod_sum (fun j (a : H) => Complex.normSq ((col j).val a))]
    simp [fun j => (col j).property.2]

theorem tensorCharacter_injective :
    Function.Injective (tensorCharacter (H := H) (n := n)) := by
  classical
  intro c d h
  have prodInner :
      (∑ g : Fin n → H, (tensorCharacter c).val g * (tensorCharacter d).val g⁻¹) =
      ∏ j, (if c j = d j then (Fintype.card H : ℂ) else 0) := by
    change (∑ g : Fin n → H, (∏ j, (c j).val (g j)) * ∏ j, (d j).val (g j)⁻¹) = _
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j (a : H) => (c j).val a * (d j).val a⁻¹)]
    simp only [character_orthogonal_sum]
  rw [h,character_orthogonal_sum,if_pos rfl] at prodInner
  funext j
  by_contra hn
  have hz := Finset.prod_eq_zero (s := Finset.univ)
    (f := fun k => if c k = d k then (Fintype.card H : ℂ) else 0) (Finset.mem_univ j) (if_neg hn)
  rw [hz] at prodInner
  exact Fintype.card_ne_zero (α := Fin n → H) (by exact_mod_cast prodInner)

theorem tensorCharacter_permute (p : Equiv.Perm (Fin n)) (c : Fin n → IrreducibleCharacter H)
    (g : Fin n → H) :
    (tensorCharacter c).val (wreathAction H n p g) = (tensorCharacter (c ∘ p)).val g := by
  change (∏ j, (c j).val (g (p.symm j))) = ∏ j, (c (p j)).val (g j)
  rw [← Equiv.prod_comp p (fun j => (c j).val (g (p.symm j)))]
  simp

theorem tensorCharacter_inertia (c : Fin n → IrreducibleCharacter H) (a : Wreath H n) :
    (∀ g, (tensorCharacter c).val (wreathAction H n a.right g) = (tensorCharacter c).val g) ↔
      a ∈ colorStabilizer H c := by
  simp only [tensorCharacter_permute]
  constructor
  · intro h
    exact congrFun (tensorCharacter_injective (Subtype.ext (funext h)))
  · intro h g
    rw [show c ∘ a.right = c from funext h]

theorem tensorCharacter_surjective :
    Function.Surjective (tensorCharacter (H := H) (n := n)) := by
  classical
  obtain ⟨m,χ,hχ⟩ := regular_character_decomposition H
  have reg (h : Fin n → H) :
      (if h = 1 then (Fintype.card (Fin n → H) : ℂ) else 0) =
        ∑ t : Fin n → Fin m, (tensorCharacter (χ ∘ t)).val h := by
    change _ = ∑ t : Fin n → Fin m, ∏ j, (χ (t j)).val (h j)
    rw [← Fintype.prod_sum (fun j (i : Fin m) => (χ i).val (h j))]
    simp_rw [← hχ]
    simp [Finset.prod_ite_zero,funext_iff]
  intro ψ
  by_contra! hno
  have orth (t : Fin n → Fin m) :=
    character_orthogonal_sum (tensorCharacter (χ ∘ t)) ψ
  simp only [if_neg (hno _)] at orth
  have z : ∑ h : Fin n → H, (if h = 1 then (Fintype.card (Fin n → H) : ℂ) else 0) *
      ψ.val h⁻¹ = 0 := by
    simp_rw [reg,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [orth,Finset.sum_const_zero]
  obtain ⟨a,ha,he⟩ := positive_degree ψ
  simp [ite_mul,he] at z
  exact (Nat.ne_of_gt ha) (by exact_mod_cast z)

noncomputable def tensorCharacterEquiv :
    (Fin n → IrreducibleCharacter H) ≃ IrreducibleCharacter (Fin n → H) :=
  Equiv.ofBijective tensorCharacter ⟨tensorCharacter_injective,tensorCharacter_surjective⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] {C : Type} {n : ℕ} (col : Fin n → C)

abbrev ColorPerms := (c : C) → Equiv.Perm {j : Fin n // col j = c}

def colorBlockPerm : colorStabilizer H col →* ColorPerms col where
  toFun g c := g.val.right.subtypePerm (p := fun j => col j = c) (fun j => by dsimp only; rw [g.property j])
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def joinColorPerm (p : ColorPerms col) : Equiv.Perm (Fin n) :=
  let e := (Equiv.sigmaFiberEquiv col).symm
  e.trans ((Equiv.sigmaCongrRight p).trans e.symm)

theorem joinColorPerm_apply (p : ColorPerms col) (j : Fin n) :
    joinColorPerm col p j = (p (col j) ⟨j,rfl⟩).val := rfl

theorem joinColorPerm_color (p : ColorPerms col) (j : Fin n) :
    col (joinColorPerm col p j) = col j := (p (col j) ⟨j,rfl⟩).property

theorem joinColorPerm_fiber (p : ColorPerms col) (c : C) (x : {j : Fin n // col j = c}) :
    joinColorPerm col p x.val = (p c x).val := by
  obtain ⟨j,rfl⟩ := x
  rfl

noncomputable def liftColorPerm : ColorPerms col →* colorStabilizer H col where
  toFun p := ⟨SemidirectProduct.inr (joinColorPerm col p),joinColorPerm_color col p⟩
  map_one' := rfl
  map_mul' p q := by
    apply Subtype.ext
    change SemidirectProduct.inr (joinColorPerm col (p*q)) =
      (SemidirectProduct.inr (joinColorPerm col p) : Wreath H n) * SemidirectProduct.inr (joinColorPerm col q)
    rw [← map_mul]
    apply congrArg
    apply Equiv.ext
    intro j
    exact (joinColorPerm_fiber col p (col j) (q (col j) ⟨j,rfl⟩)).symm

theorem colorBlockPerm_lift (p : ColorPerms col) : colorBlockPerm col (liftColorPerm (H := H) col p) = p := by
  funext c
  apply Equiv.ext
  intro j
  exact Subtype.ext (joinColorPerm_fiber col p c j)

theorem colorStabilizer_factor (g : colorStabilizer H col) :
    baseToColor col g.val.left * liftColorPerm col (colorBlockPerm col g) = g := by
  apply Subtype.ext
  exact SemidirectProduct.ext (mul_one _) rfl

theorem colorBlockPerm_ker :
    (colorBlockPerm (H := H) col).ker = (baseToColor (H := H) col).range := by
  ext g
  constructor
  · intro h
    change colorBlockPerm col g = 1 at h
    have hh := colorStabilizer_factor col g
    rw [h,map_one,mul_one] at hh
    exact ⟨_,hh⟩
  · rintro ⟨x,rfl⟩
    rfl

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] [Fintype H] {n : ℕ}

theorem tensorCharacter_remove_last (c : Fin (n+1) → IrreducibleCharacter H) (h : Fin n → H) :
    (tensorCharacter c).val (baseIncl H n h) =
      (tensorCharacter (c ∘ Fin.castSucc)).val h * charDegree (c (Fin.last n)) := by
  change (∏ j, (c j).val ((baseIncl H n h) j)) = _
  rw [Fin.prod_univ_castSucc]
  simp [baseIncl,charDegree_one,tensorCharacter]

open scoped Classical in
theorem tensorCharacter_branching (c : Fin n → IrreducibleCharacter H)
    (t : Fin (n+1) → IrreducibleCharacter H) :
    branching (baseIncl H n) (tensorCharacter c) (tensorCharacter t) =
      if c = t ∘ Fin.castSucc then (charDegree (t (Fin.last n)) : ℂ) else 0 := by
  classical
  unfold branching
  simp_rw [tensorCharacter_remove_last,char_inverse]
  let A := tensorCharacter (t ∘ Fin.castSucc)
  let B := tensorCharacter c
  have he (h : Fin n → H) : B.val h⁻¹ * (A.val h * charDegree (t (Fin.last n))) =
      (A.val h * B.val h⁻¹) * charDegree (t (Fin.last n)) := by ring
  change (∑ h, B.val h⁻¹ * (A.val h * charDegree (t (Fin.last n)))) / _ = _
  simp_rw [he,← Finset.sum_mul,character_orthogonal_sum]
  have hc : (Fintype.card (Fin n → H) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : A = B ↔ c = t ∘ Fin.castSucc := tensorCharacter_injective.eq_iff.trans eq_comm
  by_cases h : c = t ∘ Fin.castSucc
  · rw [if_pos h,if_pos (hh.mpr h)]
    field_simp
  · rw [if_neg h,if_neg (fun e => h (hh.mp e))]
    simp

theorem tensorColor_irreducible (d : IrreducibleCharacter H → ℕ)
    (R : ∀ c, H →* Matrix.GeneralLinearGroup (Fin (d c)) ℂ)
    (hR : ∀ c g, c.val g = Matrix.trace (↑(R c g) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
    (col : Fin n → IrreducibleCharacter H) : (tensorColorRep d R col).IsIrreducible := by
  classical
  have hd (c : IrreducibleCharacter H) : charDegree c = d c := by
    have hh := hR c 1
    rw [charDegree_one] at hh
    simpa using hh
  have non (j : Fin n) : NeZero (d (col j)) :=
    ⟨(hd (col j)) ▸ Nat.ne_of_gt (charDegree_pos (col j))⟩
  let _ : Nonempty (ColorBasis d col) := ⟨fun j => (0 : Fin (d (col j)))⟩
  apply simple_of_end_one
  apply (norm_iff_end_one _).mp
  have he (g : Fin n → H) : (tensorColorRep d R col).character g =
      (tensorCharacter col).val g := by
    rw [tensorColor_character]
    exact Finset.prod_congr rfl (fun j _ => (hR _ _).symm)
  simp_rw [he]
  exact (tensorCharacter col).property.2

end Critical.Gaetz

namespace Critical.Gaetz

open scoped TensorProduct

variable {k n : ℕ}

noncomputable def diagramSlots (Y : DiagramsAt k n) : (Σ j, Fin (Y.val j).cells.card) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma,Fintype.card_fin] using Y.property)

noncomputable def slotColor (Y : DiagramsAt k n) (i : Fin n) : Fin k := ((diagramSlots Y).symm i).1

noncomputable def fiberSlots (Y : DiagramsAt k n) (j : Fin k) :
    Fin (Y.val j).cells.card ≃ {i : Fin n // slotColor Y i = j} where
  toFun p := ⟨diagramSlots Y ⟨j,p⟩,by simp [slotColor]⟩
  invFun i := Fin.cast (congrArg (fun c => (Y.val c).cells.card) i.property) ((diagramSlots Y).symm i.val).2
  left_inv p := Fin.ext (congrArg (fun z : Σ j, Fin (Y.val j).cells.card => z.2.val) ((diagramSlots Y).symm_apply_apply ⟨j,p⟩))
  right_inv i := by
    apply Subtype.ext
    apply (diagramSlots Y).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Sigma.ext i.property.symm
    exact (Fin.heq_ext_iff (congrArg (fun c => (Y.val c).cells.card) i.property.symm)).mpr rfl

variable (H : Type) [Group H]

noncomputable def blockYoungAction (Y : DiagramsAt k n) (j : Fin k) :
    ComplexRep (colorStabilizer H (slotColor Y)) (ShapeTableaux (Y.val j).cells.card (Y.val j) → ℂ) :=
  (youngRep _ _).comp ((fiberSlots Y j).symm.permCongrHom.toMonoidHom.comp
    ((Pi.evalMonoidHom _ j).comp (colorBlockPerm (slotColor Y))))

noncomputable def blockDegree (Y : DiagramsAt k n) (j : Fin k) : ℕ :=
  Module.finrank ℂ (ShapeTableaux (Y.val j).cells.card (Y.val j) → ℂ)

noncomputable def blockMatrices (Y : DiagramsAt k n) (j : Fin k) :
    colorStabilizer H (slotColor Y) →* Matrix.GeneralLinearGroup (Fin (blockDegree Y j)) ℂ := by
  let _ := shapeTableaux_finite (Y.val j).cells.card (Y.val j)
  exact basedMatrix (blockYoungAction H Y j)

noncomputable def allBlocksAction (Y : DiagramsAt k n) : ComplexRep (colorStabilizer H (slotColor Y))
    (ColorBasis (blockDegree Y) id → ℂ) :=
  (tensorColorRep (blockDegree Y) (blockMatrices H Y) id).comp
    { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }

variable (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)

noncomputable def stabilizerYoungModel (Y : DiagramsAt k n) : ComplexRep (colorStabilizer H (slotColor Y))
    ((ColorBasis d (slotColor Y) → ℂ) ⊗[ℂ] (ColorBasis (blockDegree Y) id → ℂ)) :=
  Representation.tprod (Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp
    (colorExtension d R (slotColor Y))) (allBlocksAction H Y)

variable [Fintype H]

noncomputable def wreathModelSpace (Y : DiagramsAt k n) :=
  ((Wreath H n ⧸ colorStabilizer H (slotColor Y)) ×
    Fin (Module.finrank ℂ ((ColorBasis d (slotColor Y) → ℂ) ⊗[ℂ] (ColorBasis (blockDegree Y) id → ℂ))))

noncomputable def wreathYoungRep (Y : DiagramsAt k n) :
    ComplexRep (Wreath H n) (wreathModelSpace H d Y → ℂ) := by
  classical
  let _ := wreathFintype H n
  let K := colorStabilizer H (slotColor Y)
  let _ := Fintype.ofFinite (Wreath H n ⧸ K)
  exact cosetIndRep K (basedMatrix (stabilizerYoungModel H d R Y))

noncomputable def wreathYoungDegree (Y : DiagramsAt k n) : ℕ :=
  Module.finrank ℂ (wreathModelSpace H d Y → ℂ)

noncomputable def wreathYoungMatrix (Y : DiagramsAt k n) :
    Wreath H n →* Matrix.GeneralLinearGroup (Fin (wreathYoungDegree H d Y)) ℂ := by
  classical
  let _ := wreathFintype H n
  let _ : Finite (wreathModelSpace H d Y) := by unfold wreathModelSpace; infer_instance
  exact basedMatrix (wreathYoungRep H d R Y)

end Critical.Gaetz

namespace Critical.Gaetz

theorem finite_diagramsAt (k n : ℕ) : Finite (DiagramsAt k n) := by
  let _ (m : Fin (n+1)) := finite_youngShapes m.val
  let f (Y : DiagramsAt k n) (j : Fin k) : Σ m : Fin (n+1), YoungShapes m.val :=
    ⟨⟨(Y.val j).cells.card,by
      have hh := Finset.single_le_sum (f := fun l => (Y.val l).cells.card) (fun l _ => Nat.zero_le _)
        (Finset.mem_univ j)
      rw [Y.property] at hh
      exact Nat.lt_succ_of_le hh⟩,Y.val j,rfl⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext fun j =>
    congrArg (fun z : Σ m : Fin (n+1), YoungShapes m.val => z.2.val) (congrFun h j)))

theorem enumerate_base_models (H : Type) [Group H] [Fintype H] :
    ∃ (k : ℕ) (χ : Fin k ≃ IrreducibleCharacter H) (d : Fin k → ℕ)
      (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ), (∀ j, 0 < d j) ∧
      (∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ)) ∧
      ∑ j, (d j)^2 = Fintype.card H := by
  classical
  let _ := finite_characters H
  let _ := Fintype.ofFinite (IrreducibleCharacter H)
  let χ := (Fintype.equivFin (IrreducibleCharacter H)).symm
  choose d R hR using fun j => (χ j).property.1
  have hd (j) : d j = charDegree (χ j) := by
    have hh := hR j 1
    rw [charDegree_one] at hh
    simpa using hh.symm
  refine ⟨_,χ,d,R,fun j => (hd j).symm ▸ charDegree_pos _,hR,?_⟩
  simp only [hd]
  exact (χ.sum_comp (fun c => charDegree c ^ 2)).trans sum_degree_squares

theorem models_complete_of_square_sum {G I : Type} [Group G] [Fintype G] [Fintype I] (b : I → ℕ)
    (R : ∀ j, G →* Matrix.GeneralLinearGroup (Fin (b j)) ℂ)
    (hir : ∀ j, (matrixRep (R j)).IsIrreducible)
    (hsep : ∀ j l, Nonempty ((matrixRep (R j)).Equiv (matrixRep (R l))) → j = l)
    (hs : ∑ j, b j ^ 2 = Fintype.card G)
    {a : ℕ} (σ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (hσ : (matrixRep σ).IsIrreducible) :
    ∃ j, Nonempty ((matrixRep (R j)).Equiv (matrixRep σ)) := by
  classical
  let F (j : I) := @packIrrep _ _ _ _ _ _ _ (matrixRep (R j)) (hir j)
  have he (j) : charDegree (F j) = b j := by
    have hh := charDegree_one (F j)
    change (matrixRep (R j)).character 1 = _ at hh
    simpa using hh.symm
  have hi : Function.Injective F := by
    intro j l h
    let _ := hir j
    let _ := hir l
    exact hsep _ _ ((irrep_chars_iff _ _).mp (congrArg Subtype.val h))
  obtain ⟨j,hj⟩ := irreducibles_complete_of_degree_squares F hi (by simpa only [he] using hs) (packIrrep (matrixRep σ))
  let _ := hir j
  exact ⟨j,(irrep_chars_iff _ _).mp (congrArg Subtype.val hj)⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] {C : Type} {n : ℕ}

noncomputable def colorGroupFactors (col : Fin n → C) :
    ColorPerms col × (Fin n → H) ≃ colorStabilizer H col := by
  let f (z : ColorPerms col × (Fin n → H)) := liftColorPerm col z.1 * baseToColor col z.2
  have hp (z) : colorBlockPerm col (f z) = z.1 := by
    change colorBlockPerm col (liftColorPerm col _ * baseToColor col _) = _
    rw [map_mul,colorBlockPerm_lift,show colorBlockPerm col (baseToColor col z.2) = 1 from rfl,mul_one]
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have eq := (hp a).symm.trans ((congrArg (colorBlockPerm col) he).trans (hp b))
    refine Prod.ext eq ?_
    change liftColorPerm col a.1 * baseToColor col a.2 = liftColorPerm col b.1 * baseToColor col b.2 at he
    rw [eq] at he
    exact congrArg (fun z : colorStabilizer H col => z.val.left) (mul_left_cancel he)
  · intro g
    let l : colorStabilizer H col := liftColorPerm col (colorBlockPerm col g)
    have hker : l⁻¹ * g ∈ (colorBlockPerm col).ker := by
      change colorBlockPerm col (l⁻¹ * g) = 1
      rw [map_mul,map_inv,colorBlockPerm_lift,inv_mul_cancel]
    rw [colorBlockPerm_ker] at hker
    obtain ⟨a,ha⟩ := hker
    exact ⟨(colorBlockPerm col g,a),by change l * baseToColor col a = g; rw [ha,mul_inv_cancel_left]⟩

theorem allBlocks_character {k : ℕ} (Y : DiagramsAt k n) (g : colorStabilizer H (slotColor Y)) :
    (allBlocksAction H Y).character g =
      ∏ j, (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (Y.val j).cells.card)).val
        ((fiberSlots Y j).symm.permCongrHom (colorBlockPerm (slotColor Y) g j)) := by
  change (tensorColorRep (blockDegree Y) (blockMatrices H Y) id).character (fun _ => g) = _
  rw [tensorColor_character]
  apply Finset.prod_congr rfl
  intro j _
  let _ := shapeTableaux_finite (Y.val j).cells.card (Y.val j)
  exact based_trace (blockYoungAction H Y j) g

variable [Fintype H] {k : ℕ} (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
  (χ : Fin k → IrreducibleCharacter H)
  (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))

include hR in
theorem baseColor_simple (col : Fin n → Fin k) : (tensorColorRep d R col).IsIrreducible := by
  classical
  have hd (j : Fin k) : (charDegree (χ j) : ℂ) = d j := by simpa [← charDegree_one] using hR j 1
  have hn (j : Fin k) : NeZero (d j) := by
    have h : charDegree (χ j) = d j := by exact_mod_cast hd j
    exact ⟨h ▸ (charDegree_pos _).ne'⟩
  let _ : Nonempty (ColorBasis d col) := ⟨fun _ => 0⟩
  apply simple_of_end_one
  apply (norm_iff_end_one _).mp
  have he (g : Fin n → H) : (tensorColorRep d R col).character g = (tensorCharacter (χ ∘ col)).val g :=
    (tensorColor_character d R col g).trans (Finset.prod_congr rfl (fun j _ => (hR _ _).symm))
  simp_rw [he]
  exact (tensorCharacter (χ ∘ col)).property.2

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical TensorProduct

noncomputable def blockProductChar {k n : ℕ} (Y : DiagramsAt k n) (p : ColorPerms (slotColor Y)) : ℂ :=
  ∏ j, (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (Y.val j).cells.card)).val
    ((fiberSlots Y j).symm.permCongrHom (p j))

theorem blockProductChar_pair {k n : ℕ} (Y : DiagramsAt k n) :
    characterPair (blockProductChar Y) (blockProductChar Y) = 1 := by
  classical
  let c (j : Fin k) : YoungShapes (Y.val j).cells.card := ⟨Y.val j,rfl⟩
  let E (j : Fin k) := (fiberSlots Y j).symm.permCongrHom
  have hh (j : Fin k) : (∑ p : Equiv.Perm {l // slotColor Y l = j},
      (youngCharacter (c j)).val (E j p) * (youngCharacter (c j)).val (E j p)⁻¹) =
      (Fintype.card (Equiv.Perm {l // slotColor Y l = j}) : ℂ) := by
    refine (Equiv.sum_comp (E j).toEquiv (fun q => (youngCharacter (c j)).val q * (youngCharacter (c j)).val q⁻¹)).trans ?_
    rw [character_orthogonal_sum,if_pos rfl,Fintype.card_congr (E j).symm.toEquiv]
  unfold characterPair
  apply (div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero)).mpr
  change (∑ p : ColorPerms (slotColor Y), (∏ j, (youngCharacter (c j)).val (E j (p j))) *
    ∏ j, (youngCharacter (c j)).val (E j (p j)⁻¹)) = _
  simp only [← Finset.prod_mul_distrib,map_inv]
  rw [← Fintype.prod_sum (fun j (a : Equiv.Perm {l // slotColor Y l = j}) =>
    (youngCharacter (c j)).val (E j a) * (youngCharacter (c j)).val (E j a)⁻¹)]
  simp only [hh,← Nat.cast_prod]
  congr 1
  exact Fintype.card_pi.symm

theorem irrep_of_end_one {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : ComplexRep G V)
    (h : Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1) : ρ.IsIrreducible := by
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    have : Subsingleton (ρ.IntertwiningMap ρ) :=
      ⟨fun _ _ => ComplexRep.IntertwiningMap.ext (Subsingleton.elim _ _)⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    contradiction
  | inr _ => exact simple_of_end_one ρ h

theorem stabilizerYoung_irreducible {H : Type} [Group H] [Fintype H] {k n : ℕ}
    (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k → IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y : DiagramsAt k n) : (stabilizerYoungModel H d R Y).IsIrreducible := by
  classical
  let col := slotColor Y
  let S := colorStabilizer H col
  let Q := ColorPerms col
  let _ := wreathFintype H n
  let _ := Fintype.ofFinite S
  let E : ComplexRep S (ColorBasis d col → ℂ) :=
    Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp (colorExtension d R col)
  let i : (Fin n → H) →* S := baseToColor col
  let π : S →* Q := colorBlockPerm col
  let t : Q →* S := liftColorPerm col
  let e := colorGroupFactors (H := H) col
  let _ : ComplexRep.IsIrreducible (E.comp i) := baseColor_simple d R χ hR col
  have he (q : Q) (a : Fin n → H) : e (q,a) = t q * i a := rfl
  have hq (q : Q) (a : Fin n → H) : π (e (q,a)) = q := by
    rw [he,map_mul,colorBlockPerm_lift,show π (i a) = 1 from rfl,mul_one]
  let M := stabilizerYoungModel H d R Y
  have hchar : M.character = fun g => E.character g * blockProductChar Y (π g) := by
    funext g
    change ComplexRep.character (E.tprod (allBlocksAction H Y)) g = _
    rw [ComplexRep.char_tensor,Pi.mul_apply,allBlocks_character]
    rfl
  have hf : Module.finrank ℂ (M.IntertwiningMap M) = 1 := by
    apply Nat.cast_injective (R := ℂ)
    rw [hom_characterPair,hchar,tensor_inflate_pair i π t e he hq E,blockProductChar_pair,Nat.cast_one]
  exact irrep_of_end_one M hf

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

variable {k n : ℕ}

noncomputable def diagramSizes (Y : DiagramsAt k n) (j : Fin k) := (Y.val j).cells.card

theorem colorIndex_eq_multinomial (H : Type) [Group H] [Fintype H] (Y : DiagramsAt k n) :
    Nat.card (Wreath H n ⧸ colorStabilizer H (slotColor Y)) =
      Nat.multinomial Finset.univ (diagramSizes Y) := by
  classical
  let _ := wreathFintype H n
  let K := colorStabilizer H (slotColor Y)
  let m := diagramSizes Y
  have hc (j : Fin k) : Fintype.card {i // slotColor Y i = j} = m j := by
    simpa [m,diagramSizes] using (Fintype.card_congr (fiberSlots Y j).symm)
  have hk : Nat.card K = (∏ j, (m j).factorial) * (Fintype.card H)^n := by
    rw [← Nat.card_congr (colorGroupFactors (H := H) (slotColor Y))]
    simp [Nat.card_eq_fintype_card,ColorPerms,Fintype.card_pi,Fintype.card_perm,hc]
  have hw := K.card_eq_card_quotient_mul_card_subgroup
  rw [hk,wreath_card] at hw
  have hm := Nat.multinomial_spec Finset.univ m
  rw [show ∑ j, m j = n from Y.property] at hm
  have hpos : 0 < (∏ j, (m j).factorial) * (Fintype.card H)^n := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    _ = (Fintype.card H)^n * n.factorial := hw.symm
    _ = _ := by rw [← hm]; ac_rfl

theorem blockDegree_eq_charDegree (Y : DiagramsAt k n) (j : Fin k) :
    blockDegree Y j = charDegree (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (diagramSizes Y j))) := by
  let _ := shapeTableaux_finite (diagramSizes Y j) (Y.val j)
  have h := charDegree_one (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (diagramSizes Y j)))
  change (youngRep _ _).character 1 = _ at h
  rw [ComplexRep.char_one] at h
  exact_mod_cast h

theorem wreathYoungDegree_formula (H : Type) [Group H] [Fintype H] (d : Fin k → ℕ)
    (Y : DiagramsAt k n) :
    wreathYoungDegree H d Y = Nat.multinomial Finset.univ (diagramSizes Y) *
      (∏ j, d j ^ diagramSizes Y j) * ∏ j, blockDegree Y j := by
  classical
  let _ := wreathFintype H n
  let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H (slotColor Y))
  have hd : (∏ i, d (slotColor Y i)) = ∏ j, d j ^ diagramSizes Y j := by
    rw [← (diagramSlots Y).prod_comp (fun i => d (slotColor Y i)),Fintype.prod_sigma]
    simp [slotColor,diagramSizes]
  unfold wreathYoungDegree wreathModelSpace
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    ← Nat.card_eq_fintype_card,colorIndex_eq_multinomial,Module.finrank_tensorProduct]
  simp [Module.finrank_fintype_fun_eq_card,ColorBasis,Fintype.card_pi,hd,mul_assoc]

noncomputable def diagramsBySizes (k n : ℕ) :
    DiagramsAt k n ≃ Σ m : ↥(Finset.piAntidiag (Finset.univ : Finset (Fin k)) n),
      (j : Fin k) → YoungShapes (m.val j) where
  toFun Y := ⟨⟨diagramSizes Y,Finset.mem_piAntidiag.mpr ⟨Y.property,fun _ _ => Finset.mem_univ _⟩⟩,fun j => ⟨Y.val j,rfl⟩⟩
  invFun z := ⟨fun j => (z.2 j).val,by
    simp only [(z.2 _).property]
    exact (Finset.mem_piAntidiag.mp z.1.property).1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨m,hm⟩,t⟩
    apply Sigma.ext
    · exact Subtype.ext (funext fun j => (t j).property)
    · apply Function.hfunext rfl
      intro j l he
      obtain rfl : j = l := eq_of_heq he
      exact Subtype.heq_iff_coe_eq (by intro x; change (x.cells.card = (t j).val.cells.card) ↔ x.cells.card = m j; rw [(t j).property]) |>.mpr rfl

theorem youngDegree_square_sum (m : ℕ) [Fintype (YoungShapes m)] :
    ∑ t : YoungShapes m, charDegree (youngCharacter t) ^ 2 = m.factorial := by
  classical
  let _ := finite_characters (Equiv.Perm (Fin m))
  let _ := Fintype.ofFinite (IrreducibleCharacter (Equiv.Perm (Fin m)))
  change (∑ t, charDegree (youngCharacterEquiv m t) ^ 2) = _
  rw [(youngCharacterEquiv m).sum_comp (fun c => charDegree c ^ 2),sum_degree_squares,
    Fintype.card_perm,Fintype.card_fin]

theorem wreathYoungDegree_square_sum (H : Type) [Group H] [Fintype H] (d : Fin k → ℕ)
    (hs : ∑ j, d j ^ 2 = Fintype.card H) (n : ℕ) [Fintype (DiagramsAt k n)] :
    ∑ Y : DiagramsAt k n, wreathYoungDegree H d Y ^ 2 = Nat.card (Wreath H n) := by
  classical
  let _ (m : ℕ) := finite_youngShapes m
  let _ (m : ℕ) := Fintype.ofFinite (YoungShapes m)
  let A := Finset.piAntidiag (Finset.univ : Finset (Fin k)) n
  let M (m : Fin k → ℕ) := Nat.multinomial Finset.univ m
  let D (m : Fin k → ℕ) := ∏ j, d j ^ m j
  let f (z : Σ m : ↥A, (j : Fin k) → YoungShapes (m.val j)) :=
    (M z.1.val * D z.1.val * ∏ j, charDegree (youngCharacter (z.2 j))) ^ 2
  have he (Y : DiagramsAt k n) : wreathYoungDegree H d Y ^ 2 = f (diagramsBySizes k n Y) := by
    rw [wreathYoungDegree_formula]
    simp only [blockDegree_eq_charDegree]
    rfl
  simp_rw [he]
  rw [(diagramsBySizes k n).sum_comp f,Fintype.sum_sigma,wreath_card,← hs,
    Finset.sum_pow_eq_sum_piAntidiag,Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro m _
  have hm := Nat.multinomial_spec Finset.univ m.val
  rw [(Finset.mem_piAntidiag.mp m.property).1] at hm
  have hD : D m.val ^ 2 = ∏ j, (d j ^ 2) ^ m.val j := by
    unfold D
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul,← pow_mul,mul_comm]
  change (∑ t : (j : Fin k) → YoungShapes (m.val j),
    (M m.val * D m.val * ∏ j, charDegree (youngCharacter (t j))) ^ 2) = _
  simp only [mul_pow,← Finset.prod_pow,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun j (t : YoungShapes (m.val j)) => charDegree (youngCharacter t) ^ 2)]
  simp only [youngDegree_square_sum,hD,Nat.cast_id]
  rw [← hm]
  unfold M
  ring

theorem wreathYoungModels_complete (H : Type) [Group H] [Fintype H] (d : Fin k → ℕ)
    (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (hs : ∑ j, d j ^ 2 = Fintype.card H) (n : ℕ)
    (hir : ∀ Y : DiagramsAt k n, (matrixRep (wreathYoungMatrix H d R Y)).IsIrreducible)
    (hsep : ∀ Y Z : DiagramsAt k n, Nonempty ((matrixRep (wreathYoungMatrix H d R Y)).Equiv
      (matrixRep (wreathYoungMatrix H d R Z))) → Y = Z)
    {a : ℕ} (σ : Wreath H n →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (hσ : (matrixRep σ).IsIrreducible) :
    ∃ Y : DiagramsAt k n, Nonempty ((matrixRep (wreathYoungMatrix H d R Y)).Equiv (matrixRep σ)) := by
  classical
  let _ := wreathFintype H n
  let _ := finite_diagramsAt k n
  let _ := Fintype.ofFinite (DiagramsAt k n)
  exact models_complete_of_square_sum _ _ hir hsep ((wreathYoungDegree_square_sum H d hs n).trans
    Nat.card_eq_fintype_card) σ hσ

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

theorem relabeledYoung_congr {F : Type} {m : ℕ} (T : YoungShapes m) (a b : Fin m ≃ F)
    (p : Equiv.Perm F) : (youngCharacter T).val (a.symm.permCongr p) =
      (youngCharacter T).val (b.symm.permCongr p) := by
  let s := b.trans a.symm
  have he : a.symm.permCongr p = s * (b.symm.permCongr p) * s⁻¹ := by
    ext x
    simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, s]
  rw [he]
  obtain ⟨_,σ,_,hσ⟩ := unpackIrrep (youngCharacter T)
  rw [hσ]
  exact (matrixRep σ).char_conj _ _

theorem relabeledYoung_orthogonal {F : Type} [Fintype (Equiv.Perm F)] {m n : ℕ}
    (T : YoungShapes m) (U : YoungShapes n) (a : Fin m ≃ F) (b : Fin n ≃ F)
    (hne : T.val ≠ U.val) :
    ∑ p : Equiv.Perm F, (youngCharacter T).val (a.symm.permCongr p) *
      (youngCharacter U).val (b.symm.permCongr p⁻¹) = 0 := by
  obtain rfl : m = n := by simpa using Fintype.card_congr (a.trans b.symm)
  simp_rw [relabeledYoung_congr T a b]
  let e := b.symm.permCongrHom
  change (∑ p, (youngCharacter T).val (e p) * (youngCharacter U).val (e p⁻¹)) = _
  simp only [map_inv]
  refine (e.toEquiv.sum_comp (fun p => (youngCharacter T).val p * (youngCharacter U).val p⁻¹)).trans ?_
  rw [character_orthogonal_sum,if_neg (fun h => hne (congrArg Subtype.val (youngCharacter_injective _ h)))]

noncomputable def fiberProductChar {k n : ℕ} (Y : DiagramsAt k n) (c : Fin n → Fin k)
    (a : ∀ j, Fin (Y.val j).cells.card ≃ {i // c i = j}) (p : ColorPerms c) : ℂ :=
  ∏ j, (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (Y.val j).cells.card)).val ((a j).symm.permCongr (p j))

theorem product_pair_zero {I : Type} [Fintype I] {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] [t : Fintype ((i : I) → F i)]
    (a b : (i : I) → F i → ℂ) (j : I) (h : ∑ p, a j p * b j p⁻¹ = 0) :
    characterPair (fun x : (i : I) → F i => ∏ i, a i (x i)) (fun x => ∏ i, b i (x i)) = 0 := by
  classical
  let t' : Fintype ((i : I) → F i) := Pi.instFintype
  obtain rfl : t = t' := Subsingleton.elim _ _
  unfold characterPair
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  simp only [← Finset.prod_mul_distrib,Pi.inv_apply]
  exact (Fintype.prod_sum (fun i p => a i p * b i p⁻¹)).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ j) h)

theorem fiberProductChar_orthogonal {k n : ℕ} (Y Z : DiagramsAt k n) (c : Fin n → Fin k)
    (a : ∀ j, Fin (Y.val j).cells.card ≃ {i // c i = j})
    (b : ∀ j, Fin (Z.val j).cells.card ≃ {i // c i = j})
    (hne : Y ≠ Z) : characterPair (fiberProductChar Y c a) (fiberProductChar Z c b) = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, Y.val j ≠ Z.val j := by
    by_contra! h
    exact hne (Subtype.ext (funext h))
  let T (j : Fin k) : YoungShapes (Y.val j).cells.card := ⟨Y.val j,rfl⟩
  let U (j : Fin k) : YoungShapes (Z.val j).cells.card := ⟨Z.val j,rfl⟩
  let A (j : Fin k) (p : Equiv.Perm {l // c l = j}) := (youngCharacter (T j)).val ((a j).symm.permCongr p)
  let B (j : Fin k) (p : Equiv.Perm {l // c l = j}) := (youngCharacter (U j)).val ((b j).symm.permCongr p)
  exact product_pair_zero A B j (relabeledYoung_orthogonal (T j) (U j) (a j) (b j) hj)

end Critical.Gaetz

namespace Critical.Gaetz

theorem hom_zero_of_base_chars {N G V W : Type} [Group N] [Fintype N] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (i : N →* G) (P : ComplexRep G V) (Q : ComplexRep G W)
    (u v : IrreducibleCharacter N) (a b : ℂ)
    (hP : ∀ g, P.character (i g) = a * u.val g) (hQ : ∀ g, Q.character (i g) = b * v.val g)
    (hne : v ≠ u) : Module.finrank ℂ (P.IntertwiningMap Q) = 0 := by
  classical
  let A : ComplexRep N V := P.comp i
  let B : ComplexRep N W := Q.comp i
  have hh : Module.finrank ℂ (A.IntertwiningMap B) = 0 := by
    apply Nat.cast_injective (R := ℂ)
    rw [hom_characterPair,Nat.cast_zero,characterPair]
    change (∑ g, Q.character (i g) * P.character (i g⁻¹)) / _ = 0
    simp_rw [hQ,hP,show ∀ x y : ℂ, b*x*(a*y) = (a*b)*(x*y) by intros; ring,
      ← Finset.mul_sum,character_orthogonal_sum,if_neg hne]
    simp
  let _ := Module.finrank_zero_iff.mp hh
  let F (f : P.IntertwiningMap Q) : A.IntertwiningMap B :=
    ComplexRep.IntertwiningMap.ofLinearMap f.toLinearMap (fun g => f.isIntertwining (i g))
  apply Module.finrank_zero_iff.mpr
  exact ⟨fun f g => ComplexRep.IntertwiningMap.ext
    (congrArg (fun z : A.IntertwiningMap B => z.toLinearMap) (Subsingleton.elim (F f) (F g)))⟩

variable {H : Type} [Group H] {n k : ℕ}

theorem wreath_conjugate_base (s : Wreath H n) (a : Fin n → H) :
    s⁻¹ * SemidirectProduct.inl a * s =
      SemidirectProduct.inl ((wreathAction H n s.right⁻¹) (s.left⁻¹ * a * s.left)) := by
  rw [SemidirectProduct.inl_aut]
  conv_lhs => congr; congr; arg 1; rw [← SemidirectProduct.inl_left_mul_inr_right s]
  conv_lhs => rhs; rw [← SemidirectProduct.inl_left_mul_inr_right s]
  simp only [map_mul,map_inv]
  group

variable (c e : Fin n → Fin k)

noncomputable def baseToIntersection (x : Wreath H n ⧸ colorStabilizer H e) :
    (Fin n → H) →* cosetIntersection (colorStabilizer H c) (colorStabilizer H e) x :=
  (baseToColor c).codRestrict _ (fun a =>
    (coset_stabilizer_mem _ _ (fun _ _ => rfl) x _).mpr (by
      change x.out⁻¹ * SemidirectProduct.inl a * x.out ∈ _
      rw [wreath_conjugate_base]
      exact fun _ => rfl))

variable [Fintype H]

theorem color_pair_off (χ : Fin k ≃ IrreducibleCharacter H) {l m : ℕ}
    (P : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (Q : colorStabilizer H e →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (u v : ℂ) (hP : ∀ a, (matrixRep P).character (baseToColor c a) = u * (tensorCharacter (χ ∘ c)).val a)
    (hQ : ∀ a, (matrixRep Q).character (baseToColor e a) = v * (tensorCharacter (χ ∘ e)).val a)
    (x : Wreath H n ⧸ colorStabilizer H e)
    (hne : e ∘ x.out.right.symm ≠ c) :
    let _ := wreathFintype H n
    let _ := Fintype.ofFinite (colorStabilizer H c)
    let _ := Fintype.ofFinite (colorStabilizer H e)
    cosetSummand (colorStabilizer H c) (colorStabilizer H e) P Q x = 0 := by
  classical
  let L := colorStabilizer H c
  let K := colorStabilizer H e
  let i := baseToIntersection c e x
  let s := x.out
  let χ' := tensorCharacter ((χ ∘ e) ∘ s.right.symm)
  apply hom_zero_of_base_chars i _ _ (tensorCharacter (χ ∘ c)) χ' u v hP
  · intro a
    change (matrixRep Q).character (intersectionToRight L K x (i a)) = _
    have he : intersectionToRight L K x (i a) =
        baseToColor e ((wreathAction H n s.right⁻¹) (s.left⁻¹*a*s.left)) :=
      Subtype.ext ((intersectionToRight_val _ _ _ _).trans (wreath_conjugate_base _ _))
    rw [he,hQ,tensorCharacter_permute]
    obtain ⟨_,σ,_,hσ⟩ := unpackIrrep χ'
    congr 1
    change χ'.val (s.left⁻¹ * a * s.left) = χ'.val a
    rw [hσ]
    simpa using (matrixRep σ).char_conj a s.left⁻¹
  · intro h
    exact hne (funext fun j => χ.injective (congrFun (tensorCharacter_injective h) j))

theorem stabilizer_base_char (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k → IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y : DiagramsAt k n) (a : Fin n → H) :
    (matrixRep (basedMatrix (stabilizerYoungModel H d R Y))).character (baseToColor (slotColor Y) a) =
      blockProductChar Y 1 * (tensorCharacter (χ ∘ slotColor Y)).val a := by
  classical
  rw [matrixRep_character,based_trace]
  unfold stabilizerYoungModel
  rw [ComplexRep.char_tensor,Pi.mul_apply,allBlocks_character,mul_comm]
  congr 1
  change (tensorColorRep d R (slotColor Y)).character a = _
  rw [tensorColor_character]
  exact Finset.prod_congr rfl fun j _ => (hR _ _).symm

end Critical.Gaetz

namespace Critical.Gaetz

def oneColorEquiv (n : ℕ) : YoungShapes n ≃ DiagramsAt 1 n where
  toFun Y := ⟨fun _ => Y.val,by simpa using Y.property⟩
  invFun Y := ⟨Y.val 0,by simpa using Y.property⟩
  left_inv _ := rfl
  right_inv Y := Subtype.ext (funext fun j => congrArg Y.val (Subsingleton.elim 0 j))

open scoped Classical in
theorem oneColor_edges {n : ℕ} (Y : YoungShapes n) (Z : YoungShapes (n+1)) :
    diagramEdges (fun _ => 1) (oneColorEquiv _ Y) (oneColorEquiv _ Z) =
      if Y.val ≤ Z.val then 1 else 0 := by
  classical
  unfold diagramEdges
  rw [Fin.sum_univ_one]
  simp [oneColorEquiv,Y.property,Z.property]

def trivialWreathEquiv (H : Type) [Group H] [Subsingleton H] (n : ℕ) :
    Wreath H n ≃* Equiv.Perm (Fin n) where
  toFun := SemidirectProduct.right
  invFun := SemidirectProduct.inr
  left_inv _ := SemidirectProduct.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem standard_wreath_branching_one (H : Type) [Group H] [Fintype H] (hh : Fintype.card H = 1) :
    WreathBranching H := by
  obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hh
  let _ : Subsingleton H := ⟨fun x y => (ha x).trans (ha y).symm⟩
  let _ := wreathFintype H
  let e := trivialWreathEquiv H
  let label (n : ℕ) := (charEquiv (e n)).trans ((youngCharacterEquiv n).symm.trans (oneColorEquiv n))
  refine ⟨1,fun _ => 1,label,fun _ => Nat.zero_lt_one,fun n χ ψ => ?_⟩
  let Y := (youngCharacterEquiv n).symm (charEquiv (e n) χ)
  let Z := (youngCharacterEquiv (n+1)).symm (charEquiv (e (n+1)) ψ)
  have hy : youngCharacter Y = charEquiv (e n) χ := (youngCharacterEquiv _).apply_symm_apply _
  have hz : youngCharacter Z = charEquiv (e (n+1)) ψ := (youngCharacterEquiv _).apply_symm_apply _
  rw [branching_transport _ (permIncl n) (e n) (e (n+1)) (fun _ => rfl),← hy,← hz,symmetric_branching]
  exact (oneColor_edges Y Z).symm

theorem dual_tower_parameter_one {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i 1) :
    HasYoungBranching i ∧ Fintype.card (G 1) = 1 ∧ ∀ n, Nonempty (G n ≃* Wreath (G 1) n) :=
  of_standard_branching h0 hi Nat.zero_lt_one ht (standard_wreath_branching_one _ (by simpa using tower_order h0 hi ht 1))

end Critical.Gaetz
