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
import TowerUyarGraph
import TowerMaschke
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Matrix.Order
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic.LinearCombination

open Critical

namespace Critical.Gaetz

noncomputable def boundedSums (T : Finset ℂ) : ℕ → Finset ℂ
  | 0 => {0}
  | n+1 => by
    classical
    exact insert 0 (Finset.image₂ (·+·) T (boundedSums T n))

theorem sum_in_bounded (T : Finset ℂ) (n : ℕ) (s : Multiset ℂ)
    (h : s.card ≤ n) (hm : ∀ a ∈ s, a ∈ T) : s.sum ∈ boundedSums T n := by
  classical
  induction n generalizing s with
  | zero =>
    have : s = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [this,boundedSums]
  | succ n ih =>
    induction s using Multiset.induction_on with
    | empty => simp [boundedSums]
    | cons a t _ =>
      have ht : t.card ≤ n := by simpa using h
      exact Finset.mem_insert_of_mem (Finset.mem_image₂.mpr
        ⟨a,hm _ (by simp),t.sum,ih _ ht (fun x hx => hm x (by simp [hx])),by simp⟩)

theorem finite_characters (A : Type) [Group A] [Fintype A] : Finite (IrreducibleCharacter A) := by
  classical
  let M := Fintype.card A
  let roots := Polynomial.nthRootsFinset M (1 : ℂ)
  let T := boundedSums roots M
  have values (χ : IrreducibleCharacter A) (g : A) : χ.val g ∈ T := by
    obtain ⟨d,ρ,hρ⟩ := χ.property.1
    have hone : χ.val 1 = (d : ℂ) := by simpa using hρ 1
    have hn := Finset.single_le_sum (f := fun a : A => Complex.normSq (χ.val a))
      (fun a _ => Complex.normSq_nonneg _) (Finset.mem_univ (1 : A))
    dsimp only at hn
    rw [χ.property.2,hone,Complex.normSq_natCast] at hn
    have hd : d*d ≤ M := by exact_mod_cast hn
    have hdim : d ≤ M := by nlinarith [Nat.zero_le ((d-1)*(d-1)),Nat.le_mul_self d]
    rw [hρ,Matrix.trace_eq_sum_roots_charpoly]
    apply sum_in_bounded
    · exact (Polynomial.card_roots' _).trans (by simpa using hdim)
    · intro z hz
      by_cases h0 : d = 0
      · subst d
        simp at hz
      have _ : NeZero d := ⟨h0⟩
      let B : Matrix (Fin d) (Fin d) ℂ := ↑(ρ g)
      have hB : B ^ M = 1 := by
        change (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)^Fintype.card A = 1
        rw [← Units.val_pow_eq_pow_val,← map_pow,pow_card_eq_one,map_one,Units.val_one]
      have hσ := B.mem_spectrum_of_isRoot_charpoly ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz)
      have hp := spectrum.pow_mem_pow B M hσ
      rw [hB,spectrum.one_eq] at hp
      exact (Polynomial.mem_nthRootsFinset Fintype.card_pos _).mpr hp
  let F (χ : IrreducibleCharacter A) (g : A) : T := ⟨χ.val g,values χ g⟩
  exact Finite.of_injective F (fun a b h => Subtype.ext (funext fun g => congrArg Subtype.val (congrFun h g)))

end Critical.Gaetz

namespace Critical.Gaetz

open scoped ComplexOrder Matrix

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

theorem matrix_trace_inverse (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (t : G) :
    star (Matrix.trace (↑(ρ t) : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.trace (↑(ρ t⁻¹) : Matrix (Fin d) (Fin d) ℂ) := by
  classical
  let R (g : G) : Matrix (Fin d) (Fin d) ℂ := ↑(ρ g)
  let A := ∑ g : G, (R g)ᴴ * R g
  have hpos : A.PosDef := by
    have hp (g : G) : ((R g)ᴴ * R g).PosDef := Matrix.PosDef.conjTranspose_mul_self _
      (Matrix.mulVec_injective_of_isUnit (ρ g).isUnit)
    have hs (s : Finset G) (hn : s.Nonempty) : (∑ g ∈ s, (R g)ᴴ * R g).PosDef := by
      induction s using Finset.induction_on with
      | empty => simp at hn
      | insert g s h ih =>
        rw [Finset.sum_insert h]
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simpa using hp g
        · exact (hp g).add (ih hs)
    exact hs _ Finset.univ_nonempty
  obtain ⟨U,hU⟩ := hpos.isUnit
  have hm (g h : G) : R (g*h) = R g * R h := by simp [R]
  have hinv : (R t)ᴴ * A * R t = A := by
    calc
      _ = ∑ g : G, (R (g*t))ᴴ * R (g*t) := by
        simp [A,Finset.mul_sum,Finset.sum_mul,hm,Matrix.mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.mulRight t) (fun g => (R g)ᴴ * R g)
  let V : Matrix (Fin d) (Fin d) ℂ := ↑U⁻¹
  have hAV : A * V = 1 := hU ▸ U.mul_inv
  have ht : R t * R t⁻¹ = 1 := by rw [← hm,mul_inv_cancel]; simp [R]
  have he : (R t)ᴴ = (↑U : Matrix (Fin d) (Fin d) ℂ) * R t⁻¹ * V := calc
    _ = (R t)ᴴ * (A * ((R t * R t⁻¹)*V)) := by rw [ht,one_mul,hAV,mul_one]
    _ = ((R t)ᴴ * A * R t) * R t⁻¹ * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hinv,hU]
  change star (R t).trace = (R t⁻¹).trace
  rw [← Matrix.trace_conjTranspose,he]
  exact Matrix.trace_units_conj U _

theorem char_inverse (χ : IrreducibleCharacter G) (g : G) : star (χ.val g) = χ.val g⁻¹ := by
  obtain ⟨d,ρ,hρ⟩ := χ.property.1
  rw [hρ,hρ,matrix_trace_inverse ρ]

noncomputable def matrixRep (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) :
    ComplexRep G (Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp ((Units.coeHom _).comp ρ)

omit [Fintype G] in
theorem matrixRep_character (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (g : G) :
    (matrixRep ρ).character g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ) :=
  Matrix.trace_toLin'_eq _

theorem branching_finrank {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    {a b : ℕ} (i : A →* B) (χ : IrreducibleCharacter A) (ψ : IrreducibleCharacter B)
    (ρ : A →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : B →* Matrix.GeneralLinearGroup (Fin b) ℂ)
    (hρ : ∀ g, χ.val g = (matrixRep ρ).character g) (hσ : ∀ g, ψ.val g = (matrixRep σ).character g) :
    branching i χ ψ = (Module.finrank ℂ ((matrixRep ρ).IntertwiningMap ((matrixRep σ).comp i)) : ℂ) := by
  let _ : Invertible (Nat.card A : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  calc
    _ = (Nat.card A : ℂ)⁻¹ * ∑ g : A, ψ.val (i g) * χ.val g⁻¹ := by
      rw [branching,div_eq_inv_mul,Nat.card_eq_fintype_card]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [char_inverse,mul_comm]
    _ = _ := by
      simp only [hρ,hσ]
      exact ComplexRep.card_inv_mul_sum_char_mul_char_eq_finrank (matrixRep ρ) ((matrixRep σ).comp i)

end Critical.Gaetz

namespace Critical.Gaetz

open scoped MonoidAlgebra

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

noncomputable def basedMatrix (ρ : ComplexRep G V) :
    G →* Matrix.GeneralLinearGroup (Fin (Module.finrank ℂ V)) ℂ :=
  ((LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).toAlgHom.toRingHom.toMonoidHom.comp ρ).toHomUnits

omit [Fintype G] in
theorem based_trace (ρ : ComplexRep G V) (g : G) :
    Matrix.trace (↑(basedMatrix ρ g) : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) = ρ.character g := by
  change (LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) (ρ g)).trace = _
  exact (LinearMap.trace_eq_matrix_trace _ _ _).symm

theorem norm_iff_end_one (ρ : ComplexRep G V) :
    (∑ g : G, Complex.normSq (ρ.character g)) = (Fintype.card G : ℝ) ↔
      Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1 := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have hc (g : G) : star (ρ.character g) = ρ.character g⁻¹ := by
    simpa only [based_trace] using matrix_trace_inverse (basedMatrix ρ) g
  have hh := ComplexRep.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [Nat.card_eq_fintype_card] at hh
  have he (g : G) : ρ.character g * ρ.character g⁻¹ = (Complex.normSq (ρ.character g) : ℂ) := by
    rw [← hc]; exact Complex.mul_conj _
  simp_rw [he] at hh
  rw [← Complex.ofReal_sum] at hh
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eq := (inv_mul_eq_iff_eq_mul₀ hcard).mp hh
  constructor
  · intro hn
    rw [hn] at eq
    have H : (Module.finrank ℂ (ρ.IntertwiningMap ρ) : ℂ) = 1 := by
      push_cast at eq
      exact mul_left_cancel₀ hcard (by simpa using eq.symm)
    exact_mod_cast H
  · intro hn
    rw [hn] at eq
    exact_mod_cast (by simpa using eq : ((∑ g, Complex.normSq (ρ.character g) : ℝ) : ℂ) = (Fintype.card G : ℂ))

noncomputable def packIrrep (ρ : ComplexRep G V) [ρ.IsIrreducible] : IrreducibleCharacter G :=
  ⟨ρ.character,⟨⟨_,basedMatrix ρ,fun g => (based_trace ρ g).symm⟩,
    (norm_iff_end_one _).mpr (ComplexRep.IsIrreducible.finrank_intertwiningMap_self _)⟩⟩

theorem unpackIrrep (χ : IrreducibleCharacter G) :
    ∃ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      (matrixRep ρ).IsIrreducible ∧ χ.val = (matrixRep ρ).character := by
  obtain ⟨d,ρ,hρ⟩ := χ.property.1
  have hh : χ.val = (matrixRep ρ).character := funext fun g => (hρ g).trans (matrixRep_character _ _).symm
  have hd : d ≠ 0 := by
    obtain ⟨a,ha,he⟩ := positive_degree χ
    have hv : χ.val 1 = (d : ℂ) := by simpa using hρ 1
    have had : a = d := by exact_mod_cast he.symm.trans hv
    omega
  have _ : NeZero d := ⟨hd⟩
  exact ⟨d,ρ,simple_of_end_one _ ((norm_iff_end_one _).mp (hh ▸ χ.property.2)),hh⟩

end Critical.Gaetz

namespace Critical.Gaetz

theorem irrep_chars_iff {K V W : Type} [Group K] [Fintype K]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : ComplexRep K V) (σ : ComplexRep K W) [ρ.IsIrreducible] [σ.IsIrreducible] :
    ρ.character = σ.character ↔ Nonempty (ρ.Equiv σ) := by
  classical
  let _ : Invertible (Nat.card K : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  constructor
  · intro hh
    by_contra hn
    have orth := ComplexRep.char_orthonormal σ ρ
    rw [if_neg hn,← hh] at orth
    have self := ComplexRep.char_orthonormal ρ ρ
    rw [if_pos ⟨ComplexRep.Equiv.refl _⟩] at self
    exact one_ne_zero (self.symm.trans orth)
  · rintro ⟨e⟩
    exact ComplexRep.char_iso e

section
variable (H : Type) [Group H] [Fintype H] {k : ℕ} (d : Fin k → ℕ)
    (b : (n : ℕ) → DiagramsAt k n → ℕ)
    (R : ∀ n Y, Wreath H n →* Matrix.GeneralLinearGroup (Fin (b n Y)) ℂ)

/-- Four concrete representation-theoretic inputs suffice for the standard tower. -/
theorem wreath_branching_of_models (hd : ∀ j, 0 < d j)
    (irr : ∀ n Y, (matrixRep (R n Y)).IsIrreducible)
    (sep : ∀ n Y Z, Nonempty ((matrixRep (R n Y)).Equiv (matrixRep (R n Z))) → Y = Z)
    (all : ∀ n (a : ℕ) (σ : Wreath H n →* Matrix.GeneralLinearGroup (Fin a) ℂ),
      (matrixRep σ).IsIrreducible → ∃ Y, Nonempty ((matrixRep (R n Y)).Equiv (matrixRep σ)))
    (edges : ∀ n Y Z,
      (Module.finrank ℂ ((matrixRep (R n Y)).IntertwiningMap
        ((matrixRep (R (n+1) Z)).comp (stdIncl H n))) : ℂ) = diagramEdges d Y Z) :
    WreathBranching H := by
  classical
  let _ := wreathFintype H
  let F (n : ℕ) (Y : DiagramsAt k n) : IrreducibleCharacter (Wreath H n) :=
    @packIrrep _ _ _ _ _ _ _ (matrixRep (R n Y)) (irr n Y)
  have bij (n : ℕ) : Function.Bijective (F n) := by
    constructor
    · intro Y Z he
      let _ := irr n Y
      let _ := irr n Z
      exact sep n Y Z ((irrep_chars_iff _ _).mp (congrArg Subtype.val he))
    · intro χ
      obtain ⟨a,σ,hσ,hχ⟩ := unpackIrrep χ
      obtain ⟨Y,⟨e⟩⟩ := all _ _ σ hσ
      exact ⟨Y,Subtype.ext ((ComplexRep.char_iso e).trans hχ.symm)⟩
  let labels (n : ℕ) := (Equiv.ofBijective (F n) (bij n)).symm
  refine ⟨k,d,labels,hd,fun n χ ψ => ?_⟩
  obtain ⟨Y,rfl⟩ := (bij n).surjective χ
  obtain ⟨Z,rfl⟩ := (bij (n+1)).surjective ψ
  change branching _ _ _ = diagramEdges d ((Equiv.ofBijective (F n) (bij n)).symm (F n Y))
    ((Equiv.ofBijective (F (n+1)) (bij (n+1))).symm (F (n+1) Z))
  rw [Equiv.ofBijective_symm_apply_apply,Equiv.ofBijective_symm_apply_apply]
  exact (branching_finrank (stdIncl H n) (F n Y) (F (n+1) Z) _ _ (fun _ => rfl) (fun _ => rfl)).trans
    (edges n Y Z)

end

end Critical.Gaetz

namespace Critical.Gaetz

variable {G : Type} [Group G] [Fintype G]

open scoped Classical in
theorem character_orthogonal_sum (χ ψ : IrreducibleCharacter G) :
    ∑ g, χ.val g * ψ.val g⁻¹ = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  classical
  obtain ⟨_,ρ,hρ,eρ⟩ := unpackIrrep χ
  obtain ⟨_,σ,hσ,eσ⟩ := unpackIrrep ψ
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have h := ComplexRep.char_orthonormal (matrixRep ρ) (matrixRep σ)
  have he : Nonempty ((matrixRep σ).Equiv (matrixRep ρ)) ↔ χ = ψ := by
    rw [← irrep_chars_iff,← eρ,← eσ,eq_comm]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  rw [← eρ,← eσ,if_congr he rfl rfl,Nat.card_eq_fintype_card] at h
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := (inv_mul_eq_iff_eq_mul₀ hc).mp h
  split_ifs at hh ⊢ <;> simpa using hh

omit [Fintype G] in
theorem character_split {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : ComplexRep G V} (P Q : Subrepresentation ρ)
    (h : IsCompl P.toSubmodule Q.toSubmodule) (g : G) :
    ρ.character g = P.toRepresentation.character g + Q.toRepresentation.character g := by
  let e := Submodule.prodEquivOfIsCompl P.toSubmodule Q.toSubmodule h
  let f := (P.toRepresentation g).prodMap (Q.toRepresentation g)
  have he : e.conj f = ρ g := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
    change e (f (e.symm (e (u,v)))) = _
    rw [e.symm_apply_apply]
    exact ((ρ g).map_add (u : V) (v : V)).symm
  unfold ComplexRep.character
  rw [← he,LinearMap.trace_conj',LinearMap.trace_prodMap']

/-- Maschke decomposition at the level of characters, with repeated constituents. -/
theorem character_decomposition {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : ComplexRep G V) :
    ∃ (m : ℕ) (χ : Fin m → IrreducibleCharacter G), ∀ g, ρ.character g = ∑ i, (χ i).val g := by
  classical
  generalize he : Module.finrank ℂ V = a
  induction a using Nat.strong_induction_on generalizing V with
  | h a ih =>
    cases subsingleton_or_nontrivial V with
    | inl hs =>
      refine ⟨0,Fin.elim0,fun g => ?_⟩
      simp [ComplexRep.character,Subsingleton.elim (ρ g) 0]
    | inr hn =>
      by_cases hir : ρ.IsIrreducible
      · exact ⟨1,fun _ => packIrrep ρ,fun _ => by simp [packIrrep]⟩
      let _ : Nontrivial (Subrepresentation ρ) := ⟨⊥,⊤,fun hh =>
        bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule hh)⟩
      obtain ⟨P,hP,hT⟩ : ∃ P : Subrepresentation ρ, P ≠ ⊥ ∧ P ≠ ⊤ := by
        by_contra! hh
        exact hir ⟨fun P => or_iff_not_imp_left.mpr (hh P)⟩
      obtain ⟨Q,hQ⟩ := Subrepresentation.exists_isCompl P
      have hc : IsCompl P.toSubmodule Q.toSubmodule := ⟨disjoint_iff.mpr
        (congrArg Subrepresentation.toSubmodule hQ.inf_eq_bot),codisjoint_iff.mpr
        (congrArg Subrepresentation.toSubmodule hQ.sup_eq_top)⟩
      have hp := Submodule.finrank_lt (fun hh => hT (Subrepresentation.toSubmodule_injective hh))
      have hq := Submodule.finrank_lt (s := Q.toSubmodule) (fun hh =>
        hP (Subrepresentation.toSubmodule_injective (by change P.toSubmodule = ⊥; simpa [hh] using hc.inf_eq_bot)))
      obtain ⟨m,χ,hm⟩ := ih _ (hp.trans_eq he) P.toRepresentation rfl
      obtain ⟨l,ψ,hl⟩ := ih _ (hq.trans_eq he) Q.toRepresentation rfl
      refine ⟨m+l,Fin.addCases χ ψ,fun g => ?_⟩
      rw [character_split P Q hc,hm,hl,Fin.sum_univ_add]
      simp

noncomputable def permMatrixHom {I : Type} [Fintype I] [DecidableEq I] :
    Equiv.Perm I →* Matrix I I ℂ where
  toFun p := (p⁻¹).permMatrix ℂ
  map_one' := by
    apply Matrix.toLin'.injective
    ext v i
    simp [Pi.single_apply]
  map_mul' p q := by
    apply Matrix.toLin'.injective
    ext v i
    simp [Matrix.permMatrix_mulVec]

open scoped Classical in
theorem regular_character_decomposition (G : Type) [Group G] [Fintype G] :
    ∃ (m : ℕ) (χ : Fin m → IrreducibleCharacter G), ∀ g : G,
      (if g = 1 then (Fintype.card G : ℂ) else 0) = ∑ i, (χ i).val g := by
  classical
  let π := MulAction.toPermHom G G
  let ρ : ComplexRep G (G → ℂ) := Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp
    ((permMatrixHom).comp π)
  obtain ⟨m,χ,hχ⟩ := character_decomposition ρ
  refine ⟨m,χ,fun g => ?_⟩
  rw [← hχ]
  by_cases hg : g = 1
  · subst g
    simp
  rw [if_neg hg]
  change 0 = LinearMap.trace ℂ _ (Matrix.toLin' (((π g)⁻¹).permMatrix ℂ))
  rw [Matrix.trace_toLin'_eq,Matrix.trace_permutation]
  have hf : Function.fixedPoints (⇑(π g)⁻¹) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    change g⁻¹ * x = x at h
    exact hg (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul x).symm)))
  rw [hf,Set.ncard_empty,Nat.cast_zero]

end Critical.Gaetz

namespace Critical.Gaetz

theorem irreducible_card_le_classes {G I : Type} [Group G] [Fintype G] [Fintype I]
    (index : G → I) (hc : ∀ a b, index a = index b → IsConj a b) :
    Nat.card (IrreducibleCharacter G) ≤ Fintype.card I := by
  classical
  let _ := finite_characters G
  let _ := Fintype.ofFinite (IrreducibleCharacter G)
  let r (i : Set.range index) := i.property.choose
  let v (χ : IrreducibleCharacter G) (i : Set.range index) := χ.val (r i)
  have he (χ : IrreducibleCharacter G) (g : G) : v χ ⟨index g,g,rfl⟩ = χ.val g := by
    obtain ⟨c,hc⟩ := isConj_iff.mp
      (hc g (r ⟨index g,g,rfl⟩) (Exists.choose_spec (show ∃ a, index a = index g from ⟨g,rfl⟩)).symm)
    obtain ⟨_,ρ,_,hχ⟩ := unpackIrrep χ
    change χ.val (r _) = _
    rw [← hc,hχ,ComplexRep.char_conj]
  have lind : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha χ
    have hh (g : G) := congrFun ha (⟨index g,g,rfl⟩ : Set.range index)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,Pi.zero_apply] at hh
    have hz : (∑ g : G, (∑ ψ, a ψ * ψ.val g) * χ.val g⁻¹) = 0 := by simp [hh]
    simp_rw [Finset.sum_mul,mul_assoc] at hz
    rw [Finset.sum_comm] at hz
    simp_rw [← Finset.mul_sum,character_orthogonal_sum] at hz
    simpa [mul_ite] using hz
  have bound := lind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at bound
  rw [Nat.card_eq_fintype_card]
  exact bound.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

end Critical.Gaetz

namespace Critical.Gaetz

variable {N G V W : Type} [Group N] [Fintype N] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem coset_trace_sum (i : N →* G) (θ : ComplexRep G V) (t : G)
    (ht : ∀ v, (∀ a, θ (i a) v = v) → θ t v = v) :
    ∑ a, θ.character (t * i a) = ∑ a, θ.character (i a) := by
  let S := ∑ a, θ (i a)
  have he (b : N) : θ (i b) * S = S := by
    change θ (i b) * (∑ a, θ (i a)) = _
    simp only [Finset.mul_sum,← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft b) (fun a => θ (i a))
  have hs : θ t * S = S := LinearMap.ext (fun v => ht (S v)
    (fun a => LinearMap.congr_fun (he a) v))
  simpa only [ComplexRep.character,S,Finset.mul_sum,map_mul,map_sum] using congrArg (LinearMap.trace ℂ V) hs

omit [Fintype N] in
theorem scalar_end_fixed (i : N →* G) (ρ : ComplexRep G V)
    [hir : ComplexRep.IsIrreducible (ρ.comp i)] (t : G) (f : Module.End ℂ V)
    (hf : ∀ a, Representation.linHom ρ ρ (i a) f = f) : Representation.linHom ρ ρ t f = f := by
  let σ : ComplexRep N V := ρ.comp i
  have hh : ∀ a, σ a ∘ₗ f ∘ₗ σ a⁻¹ = f := by
    intro a
    simpa only [Representation.linHom_apply,σ,MonoidHom.comp_apply,map_inv] using hf a
  let L : σ.IntertwiningMap σ := ⟨f, hh⟩
  obtain ⟨z,hz⟩ := ComplexRep.IsIrreducible.scalar L
  have he : z • (1 : Module.End ℂ V) = f := congrArg ComplexRep.IntertwiningMap.toLinearMap hz
  rw [← he,map_smul]
  congr 1
  change ρ t * 1 * ρ t⁻¹ = 1
  rw [mul_one,← map_mul,mul_inv_cancel,map_one]

theorem irreducible_coset_orthogonality (i : N →* G) (ρ : ComplexRep G V)
    [hir : ComplexRep.IsIrreducible (ρ.comp i)] (t : G) :
    ∑ a, ρ.character (t*i a)⁻¹ * ρ.character (t*i a) = (Fintype.card N : ℂ) := by
  let σ : ComplexRep N V := ρ.comp i
  have he := coset_trace_sum i (Representation.linHom ρ ρ) t (scalar_end_fixed i ρ t)
  simp only [ComplexRep.char_linHom] at he
  rw [he]
  let _ : Invertible (Nat.card N : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have hh := ComplexRep.char_orthonormal σ σ
  rw [if_pos ⟨ComplexRep.Equiv.refl _⟩,Nat.card_eq_fintype_card] at hh
  have hc : (Fintype.card N : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have H := (inv_mul_eq_iff_eq_mul₀ hc).mp hh
  rw [mul_one] at H
  refine (Finset.sum_congr rfl (fun a _ => ?_)).trans H
  change ρ.character (i a)⁻¹ * ρ.character (i a) = ρ.character (i a) * ρ.character (i a⁻¹)
  rw [map_inv,mul_comm]

end Critical.Gaetz

namespace Critical.Gaetz

variable {G : Type} [Group G] [Fintype G]

noncomputable def charDegree (χ : IrreducibleCharacter G) : ℕ := (positive_degree χ).choose

theorem charDegree_pos (χ : IrreducibleCharacter G) : 0 < charDegree χ := (positive_degree χ).choose_spec.1

theorem charDegree_one (χ : IrreducibleCharacter G) : χ.val 1 = (charDegree χ : ℂ) :=
  (positive_degree χ).choose_spec.2

theorem sum_degree_squares [Fintype (IrreducibleCharacter G)] :
    ∑ χ : IrreducibleCharacter G, charDegree χ ^ 2 = Fintype.card G := by
  classical
  obtain ⟨m,L,hL⟩ := regular_character_decomposition G
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have count (χ : IrreducibleCharacter G) :
      (Finset.univ.filter (fun i => L i = χ)).card = charDegree χ := by
    have hh : (∑ i, if L i = χ then (Fintype.card G : ℂ) else 0) =
        (Fintype.card G : ℂ) * χ.val 1 := calc
      _ = ∑ i, ∑ g, (L i).val g * χ.val g⁻¹ := by simp_rw [character_orthogonal_sum]
      _ = ∑ g, (∑ i, (L i).val g) * χ.val g⁻¹ := by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = _ := by simp_rw [← hL]; simp [ite_mul]
    rw [charDegree_one] at hh
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hh
    exact_mod_cast (mul_right_cancel₀ hc (hh.trans (mul_comm _ _)))
  have ht := hL 1
  simp only [charDegree_one] at ht
  have he : Fintype.card G = ∑ i, charDegree (L i) := by exact_mod_cast ht
  rw [he]
  calc
    _ = ∑ χ, ∑ i ∈ Finset.univ.filter (fun i => L i = χ), charDegree (L i) := by
      apply Finset.sum_congr rfl
      intro χ _
      calc
        _ = (Finset.univ.filter (fun i => L i = χ)).card * charDegree χ := by rw [count,pow_two]
        _ = ∑ i ∈ Finset.univ.filter (fun i => L i = χ), charDegree χ := by simp
        _ = _ := Finset.sum_congr rfl (fun i hi =>
          congrArg charDegree (Finset.mem_filter.mp hi).2.symm)
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (L i)) _

/-- Distinct irreducibles whose squared degrees exhaust the group order give all labels. -/
theorem irreducibles_complete_of_degree_squares {I : Type} [Fintype I]
    (F : I → IrreducibleCharacter G) (hinj : Function.Injective F)
    (hs : ∑ i, charDegree (F i) ^ 2 = Fintype.card G) : Function.Surjective F := by
  classical
  let _ := finite_characters G
  let _ := Fintype.ofFinite (IrreducibleCharacter G)
  have he : (∑ χ ∈ Finset.univ.image F, charDegree χ ^ 2) =
      ∑ χ : IrreducibleCharacter G, charDegree χ ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h),hs,sum_degree_squares]
  intro χ
  by_contra! hχ
  have hmem : χ ∉ Finset.univ.image F := by simpa using hχ
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert χ (Finset.univ.image F)))
    (f := fun x => charDegree x ^ 2) (fun x _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hmem,he] at hle
  have hp := pow_pos (charDegree_pos χ) 2
  exact (not_le_of_gt (Nat.lt_add_of_pos_left hp)) hle

end Critical.Gaetz
