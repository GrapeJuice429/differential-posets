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
import Mathlib.GroupTheory.DoubleCoset

open Critical

namespace Critical.Gaetz

open scoped Classical

section
variable {G K X : Type} [Group G] [Group K] [MulAction G X] [Fintype X] {d : ℕ}
    (c : G → X → K) (h1 : ∀ x, c 1 x = 1)
    (hm : ∀ a b x, c (a*b) x = c a (b • x) * c b x)
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ)

noncomputable def actionBlock (g : G) : Matrix (X × Fin d) (X × Fin d) ℂ :=
  fun i j => if i.1 = g • j.1 then (↑(R (c g j.1)) : Matrix _ _ ℂ) i.2 j.2 else 0

include h1 hm in
noncomputable def actionBlockHom [DecidableEq X] : G →* Matrix (X × Fin d) (X × Fin d) ℂ := by
  classical
  refine ⟨⟨actionBlock c R,?_⟩,?_⟩
  · ext ⟨x,i⟩ ⟨y,j⟩
    simp [actionBlock,h1,Matrix.one_apply,Prod.mk.injEq,ite_and]
  · intro a b
    ext ⟨x,i⟩ ⟨y,j⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (b • y)]
    · simp [actionBlock,hm,mul_smul,Matrix.mul_apply,ite_mul,Finset.sum_ite_irrel]
    · intro z _ hz
      simp [actionBlock,hz]
    · simp

theorem actionBlock_trace (g : G) :
    Matrix.trace (actionBlock c R g) =
      ∑ x, if x = g • x then Matrix.trace (↑(R (c g x)) : Matrix (Fin d) (Fin d) ℂ) else 0 := by
  classical
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = g • x
  · simp only [Matrix.diag_apply,actionBlock,if_pos hx]
  · simp only [Matrix.diag_apply,actionBlock,if_neg hx,Finset.sum_const_zero]

end

variable {G : Type} [Group G] (K : Subgroup G)

noncomputable def cosetTransport (g : G) (x : G ⧸ K) : K :=
  ⟨(g • x).out⁻¹ * (g * x.out), QuotientGroup.eq.mp (by
    rw [QuotientGroup.out_eq',← smul_eq_mul,MulAction.Quotient.mk_smul_out])⟩

theorem cosetTransport_one (x : G ⧸ K) : cosetTransport K 1 x = 1 := by
  apply Subtype.ext
  change (1 • x).out⁻¹ * (1 * x.out) = 1
  simp

theorem cosetTransport_mul (a b : G) (x : G ⧸ K) :
    cosetTransport K (a*b) x = cosetTransport K a (b • x) * cosetTransport K b x := by
  apply Subtype.ext
  change ((a*b) • x).out⁻¹ * (a*b*x.out) = _ * (a * (b • x).out) * ((b • x).out⁻¹ * (b * x.out))
  rw [mul_smul]
  group

variable [Fintype (G ⧸ K)] {d : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ)

noncomputable def cosetIndRep : ComplexRep G ((G ⧸ K) × Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp
    (actionBlockHom (cosetTransport K) (cosetTransport_one K) (cosetTransport_mul K) R)

theorem cosetInd_character (g : G) : (cosetIndRep K R).character g =
    ∑ x : G ⧸ K, if x = g • x then (matrixRep R).character (cosetTransport K g x) else 0 := by
  change LinearMap.trace ℂ _ (Matrix.toLin' _) = _
  rw [Matrix.trace_toLin'_eq]
  change (actionBlock (cosetTransport K) R g).trace = _
  rw [actionBlock_trace]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp only [matrixRep_character]

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

variable {G : Type} [Group G] [Fintype G] (K : Subgroup G) [Fintype K] [Fintype (G ⧸ K)]
    {d : ℕ} (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem induced_character_formula (g : G) :
    (cosetIndRep K R).character g = induce K.subtype (matrixRep R).character g := by
  classical
  rw [cosetInd_character,induce]
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := K)
  let f (q : G ⧸ K) := if q = g • q then (matrixRep R).character (cosetTransport K g q) else 0
  have hh (t : G) : (∑ a : K, if t⁻¹*g*t = K.subtype a then (matrixRep R).character a else 0) =
      f (e t).1 := by
    let q : G ⧸ K := QuotientGroup.mk t
    change _ = f q
    have hfix : q = g • q ↔ t⁻¹*g*t ∈ K := by
      change QuotientGroup.mk t = (QuotientGroup.mk (g*t) : G ⧸ K) ↔ _
      rw [QuotientGroup.eq,mul_assoc]
    by_cases h : q = g • q
    · let a : K := ⟨t⁻¹*g*t,hfix.mp h⟩
      have ha (b : K) : t⁻¹*g*t = K.subtype b ↔ a = b := ⟨fun he => Subtype.ext he,congrArg Subtype.val⟩
      simp only [ha,Finset.sum_ite_eq,Finset.mem_univ,if_true,f,if_pos h]
      obtain ⟨s,hs⟩ := QuotientGroup.mk_out_eq_mul (s := K) t
      have he : cosetTransport K g q = s⁻¹ * a * s := by
        apply Subtype.ext
        change (g • q).out⁻¹ * (g*q.out) = (s.val)⁻¹ * (t⁻¹*g*t) * s.val
        rw [← h,show q.out = t * s.val from hs]
        group
      rw [he]
      simpa using (ComplexRep.char_conj (matrixRep R) a s⁻¹).symm
    · have hne (a : K) : t⁻¹*g*t ≠ K.subtype a := fun hh => h (hfix.mpr (hh ▸ a.property))
      simp only [if_neg (hne _),Finset.sum_const_zero,f,if_neg h]
  simp_rw [hh]
  rw [e.sum_comp (fun p : (G ⧸ K) × K => f p.1),Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  change (∑ q, f q) = _
  field_simp

theorem induction_reciprocity {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    (i : A →* B) (χ : A → ℂ) (ψ : B → ℂ) (hψ : IsClassFunction ψ) :
    (∑ g : B, induce i χ g * ψ g⁻¹) / Fintype.card B =
      (∑ a : A, χ a * ψ ((i a)⁻¹)) / Fintype.card A := by
  classical
  have hh (t : B) (a : A) :
      ∑ g : B, (if t⁻¹*g*t = i a then χ a else 0) * ψ g⁻¹ = χ a * ψ (i a)⁻¹ := by
    have he (g : B) : t⁻¹*g*t = i a ↔ g = t*i a*t⁻¹ := by
      constructor <;> intro h
      · rw [← h]; group
      · rw [h]; group
    simp only [he,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      mul_inv_rev,inv_inv]
    congr 1
    simpa [mul_assoc] using hψ t⁻¹ (i a)⁻¹
  have hs : (∑ g : B, (∑ t : B, ∑ a : A, if t⁻¹*g*t = i a then χ a else 0) * ψ g⁻¹) =
      Fintype.card B * (∑ a : A, χ a * ψ (i a)⁻¹) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A)),hh]
    simp [Finset.mul_sum]
  simp only [induce,div_mul_eq_mul_div,← Finset.sum_div,hs]
  field_simp

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

variable {G K X : Type} [Group G] [Group K] [MulAction G X]
    (c : G → X → K) (h1 : ∀ x, c 1 x = 1)
    (hm : ∀ a b x, c (a*b) x = c a (b • x) * c b x)

noncomputable def isotropyHom (x : X) : MulAction.stabilizer G x →* K where
  toFun g := c g.val x
  map_one' := h1 x
  map_mul' a b := (hm a b x).trans (by rw [show (b : G) • x = x from b.property])

include hm in
theorem cocycle_fixed_conjugate (x : X) (g : G) (q : G ⧸ MulAction.stabilizer G x)
    (hq : g • q = q) :
    c g (q.out • x) = c q.out x * c (cosetTransport (MulAction.stabilizer G x) g q).val x *
      (c q.out x)⁻¹ := by
  let r := cosetTransport (MulAction.stabilizer G x) g q
  have he : g*q.out = q.out*r.val := by
    change g*q.out = q.out * ((g • q).out⁻¹ * (g*q.out))
    rw [hq,mul_inv_cancel_left]
  have hr : r.val • x = x := r.property
  have hh := congrArg (fun z => c z x) he
  dsimp only at hh
  rw [hm,hm,hr] at hh
  exact eq_mul_inv_of_mul_eq hh

variable {d : ℕ} (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem orbit_ind_character (x : X) [Fintype (G ⧸ MulAction.stabilizer G x)] (g : G) :
    (cosetIndRep (MulAction.stabilizer G x) (R.comp (isotropyHom c h1 hm x))).character g =
      ∑ q : G ⧸ MulAction.stabilizer G x, if q.out • x = g • (q.out • x)
        then (matrixRep R).character (c g (q.out • x)) else 0 := by
  classical
  rw [cosetInd_character]
  apply Finset.sum_congr rfl
  intro q _
  have hx : MulAction.ofQuotientStabilizer G x q = q.out • x := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hiff : q = g • q ↔ q.out • x = g • (q.out • x) := by
    rw [← hx,← MulAction.ofQuotientStabilizer_smul]
    exact (MulAction.injective_ofQuotientStabilizer G x).eq_iff.symm
  by_cases h : q = g • q
  · rw [if_pos h,if_pos (hiff.mp h),cocycle_fixed_conjugate c hm x g q h.symm,
      ComplexRep.char_conj]
    rfl
  · rw [if_neg h,if_neg (fun e => h (hiff.mpr e))]

/-- Splitting a block representation into orbits gives an induction formula on each orbit. -/
theorem orbit_induction_sum [Fintype X] [Fintype (Quotient (MulAction.orbitRel G X))]
    [∀ o : Quotient (MulAction.orbitRel G X), Fintype (G ⧸ MulAction.stabilizer G o.out)] (g : G) :
    Matrix.trace (actionBlock c R g) = ∑ o : Quotient (MulAction.orbitRel G X),
      (cosetIndRep (MulAction.stabilizer G o.out) (R.comp (isotropyHom c h1 hm o.out))).character g := by
  classical
  rw [actionBlock_trace]
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X
  have he (o : Quotient (MulAction.orbitRel G X)) (q : G ⧸ MulAction.stabilizer G o.out) :
      e.symm ⟨o,q⟩ = q.out • o.out := by
    change MulAction.ofQuotientStabilizer G o.out q = _
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [← e.symm.sum_comp (fun x => if x = g • x then
    Matrix.trace (↑(R (c g x)) : Matrix (Fin d) (Fin d) ℂ) else 0),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro o _
  rw [orbit_ind_character]
  simp only [he,matrixRep_character]

end Critical.Gaetz

namespace Critical.Gaetz

variable {D G : Type} [Group D] [Group G] (i : D →* G) (K : Subgroup G)
    [MulAction D (G ⧸ K)] (act : ∀ a : D, ∀ x : G ⧸ K, a • x = i a • x)

abbrev restrictedOrbit (g : G) : Quotient (MulAction.orbitRel D (G ⧸ K)) :=
  Quotient.mk _ (QuotientGroup.mk g)

include act in
theorem restrictedOrbit_eq (a b : G) :
    restrictedOrbit (D := D) K a = restrictedOrbit (D := D) K b ↔
      DoubleCoset.mk i.range K a = DoubleCoset.mk i.range K b := by
  rw [DoubleCoset.eq]
  change Quotient.mk _ (QuotientGroup.mk a : G ⧸ K) = Quotient.mk _ (QuotientGroup.mk b) ↔ _
  rw [eq_comm,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨d,hd⟩
    rw [act] at hd
    change (QuotientGroup.mk (i d*a) : G ⧸ K) = QuotientGroup.mk b at hd
    exact ⟨i d,⟨d,rfl⟩,_,QuotientGroup.eq.mp hd,(mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨_,⟨d,rfl⟩,k,hk,rfl⟩
    refine ⟨d,?_⟩
    rw [act]
    change (QuotientGroup.mk (i d*a) : G ⧸ K) = QuotientGroup.mk (i d*a*k)
    exact (QuotientGroup.mk_mul_of_mem _ hk).symm

noncomputable def doubleCosetOrbitEquiv :
    DoubleCoset.Quotient (G := G) i.range K ≃ Quotient (MulAction.orbitRel D (G ⧸ K)) := by
  let f : DoubleCoset.Quotient (G := G) i.range K → Quotient (MulAction.orbitRel D (G ⧸ K)) :=
    Quotient.lift (restrictedOrbit (D := D) K)
      (fun a b h => (restrictedOrbit_eq i K act a b).mpr (Quotient.sound h))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact (restrictedOrbit_eq i K act x y).mp
  · intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      induction x using Quotient.inductionOn' with
      | _ g => exact ⟨DoubleCoset.mk _ _ g,rfl⟩

include act in
theorem coset_stabilizer_mem (q : G ⧸ K) (a : D) :
    a ∈ MulAction.stabilizer D q ↔ q.out⁻¹ * i a * q.out ∈ K := by
  change a • q = q ↔ _
  rw [act,eq_comm]
  conv_lhs => lhs; rw [← QuotientGroup.out_eq' q]
  conv_lhs => rhs; rw [← MulAction.Quotient.mk_smul_out K (i a) q]
  rw [QuotientGroup.eq,mul_assoc]
  rfl

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

variable {D G : Type} [Group D] [Group G] (i : D →* G) (K : Subgroup G)
    [MulAction D (G ⧸ K)] (act : ∀ a : D, ∀ x : G ⧸ K, a • x = i a • x)

noncomputable def restrictionCoset (o : DoubleCoset.Quotient (G := G) i.range K) : G ⧸ K :=
  (doubleCosetOrbitEquiv i K act o).out

noncomputable def restrictionIsotropy (x : G ⧸ K) : MulAction.stabilizer D x →* K where
  toFun a := cosetTransport K (i a) x
  map_one' := by simp [cosetTransport_one]
  map_mul' a b := by
    change cosetTransport K (i (a*b)) x = _
    rw [map_mul,cosetTransport_mul,← act,show (b : D) • x = x from b.property]

theorem restrictionCoset_rep (o : DoubleCoset.Quotient (G := G) i.range K) :
    DoubleCoset.mk i.range K (restrictionCoset i K act o).out = o := by
  apply (doubleCosetOrbitEquiv i K act).injective
  change Quotient.mk _ (QuotientGroup.mk (restrictionCoset i K act o).out : G ⧸ K) = _
  rw [QuotientGroup.out_eq']
  exact Quotient.out_eq _

theorem restrictionIsotropy_apply (x : G ⧸ K) (a : MulAction.stabilizer D x) :
    (restrictionIsotropy i K act x a).val = x.out⁻¹ * i a * x.out := by
  change (i a • x).out⁻¹ * (i a * x.out) = _
  rw [← act,show (a : D) • x = x from a.property,mul_assoc]

/-- Character form of the Mackey restriction formula, for any homomorphism into the ambient group. -/
theorem mackey_restriction_character [Fintype (G ⧸ K)] [Fintype (DoubleCoset.Quotient (G := G) i.range K)]
    [∀ x : G ⧸ K, Fintype (D ⧸ MulAction.stabilizer D x)] {d : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (a : D) :
    (cosetIndRep K R).character (i a) =
      ∑ o : DoubleCoset.Quotient (G := G) i.range K,
        (cosetIndRep (MulAction.stabilizer D (restrictionCoset i K act o))
          (R.comp (restrictionIsotropy i K act (restrictionCoset i K act o)))).character a := by
  classical
  let c (b : D) (x : G ⧸ K) := cosetTransport K (i b) x
  have h1 (x : G ⧸ K) : c 1 x = 1 := by simp [c,cosetTransport_one]
  have hm (b b' : D) (x : G ⧸ K) : c (b*b') x = c b (b' • x) * c b' x := by
    simp only [c,map_mul,cosetTransport_mul,act]
  let e := doubleCosetOrbitEquiv i K act
  let _ := Fintype.ofEquiv _ e
  have hh := orbit_induction_sum c h1 hm R a
  rw [actionBlock_trace] at hh
  rw [cosetInd_character]
  simp only [act,c, matrixRep_character] at hh ⊢
  refine hh.trans ?_
  exact (e.sum_comp (fun o => (cosetIndRep (MulAction.stabilizer D o.out)
    (R.comp (isotropyHom c h1 hm o.out))).character a)).symm

end Critical.Gaetz

namespace Critical.Gaetz

noncomputable def characterPair {G : Type} [Group G] [Fintype G] (χ ψ : G → ℂ) : ℂ :=
  (∑ g, χ g * ψ g⁻¹) / Fintype.card G

theorem characterPair_comm {G : Type} [Group G] [Fintype G] (χ ψ : G → ℂ) :
    characterPair χ ψ = characterPair ψ χ := by
  unfold characterPair
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => χ g * ψ g⁻¹)]
  simp [mul_comm]

theorem characterPair_sum {G I : Type} [Group G] [Fintype G] [Fintype I] (χ : I → G → ℂ) (ψ : G → ℂ) :
    characterPair (fun g => ∑ i, χ i g) ψ = ∑ i, characterPair (χ i) ψ := by
  simp only [characterPair,Finset.sum_mul,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem hom_characterPair {G V W : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : ComplexRep G V) (σ : ComplexRep G W) :
    (Module.finrank ℂ (ρ.IntertwiningMap σ) : ℂ) = characterPair σ.character ρ.character := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  simpa only [characterPair,div_eq_inv_mul,Nat.card_eq_fintype_card] using
    (ComplexRep.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ).symm

theorem induced_characterPair {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (K : Subgroup G) [Fintype K] [Fintype (G ⧸ K)] {d : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (ρ : ComplexRep G V) :
    characterPair (cosetIndRep K R).character ρ.character =
      characterPair (matrixRep R).character (ComplexRep.character (ρ.comp K.subtype)) := by
  rw [show (cosetIndRep K R).character = induce K.subtype (matrixRep R).character from
    funext (induced_character_formula K R)]
  exact induction_reciprocity K.subtype (matrixRep R).character ρ.character
    (fun g x => by simpa using ρ.char_conj x g⁻¹)

theorem mackey_restriction_finrank {D G V : Type} [Group D] [Fintype D] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (i : D →* G) (K : Subgroup G)
    [MulAction D (G ⧸ K)] (act : ∀ a : D, ∀ x : G ⧸ K, a • x = i a • x)
    [Fintype (G ⧸ K)] [Fintype (DoubleCoset.Quotient (G := G) i.range K)]
    [∀ x : G ⧸ K, Fintype (D ⧸ MulAction.stabilizer D x)]
    [∀ x : G ⧸ K, Fintype (MulAction.stabilizer D x)] {d : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (ρ : ComplexRep D V) :
    Module.finrank ℂ (ρ.IntertwiningMap ((cosetIndRep K R).comp i)) =
      ∑ o : DoubleCoset.Quotient (G := G) i.range K,
        Module.finrank ℂ (ComplexRep.IntertwiningMap (ρ.comp (MulAction.stabilizer D (restrictionCoset i K act o)).subtype)
          (matrixRep (R.comp (restrictionIsotropy i K act (restrictionCoset i K act o))))) := by
  classical
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum,hom_characterPair]
  have he := funext (mackey_restriction_character i K act R)
  change characterPair (fun g => (cosetIndRep K R).character (i g)) _ = _
  rw [he,characterPair_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [hom_characterPair,induced_characterPair]

end Critical.Gaetz

namespace Critical.Gaetz

variable {N G Q V : Type} [Group N] [Fintype N] [Group G] [Fintype G] [Group Q] [Fintype Q]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (i : N →* G) (π : G →* Q) (t : Q → G) (e : Q × N ≃ G)
    (he : ∀ q a, e (q,a) = t q * i a) (hq : ∀ q a, π (e (q,a)) = q)
    (ρ : ComplexRep G V) [ComplexRep.IsIrreducible (ρ.comp i)]

include he hq in
/-- Tensoring quotient characters by an extension of a kernel irreducible preserves the pairing. -/
theorem tensor_inflate_pair (f g : Q → ℂ) :
    characterPair (fun a => ρ.character a * f (π a)) (fun a => ρ.character a * g (π a)) =
      characterPair f g := by
  classical
  have hc : Fintype.card G = Fintype.card Q * Fintype.card N :=
    (Fintype.card_congr e).symm.trans (Fintype.card_prod _ _)
  let val (a : G) := (ρ.character a * f (π a)) * (ρ.character a⁻¹ * g (π a⁻¹))
  have hs (q : Q) : ∑ a, val (e (q,a)) = (Fintype.card N : ℂ) * (f q * g q⁻¹) := by
    calc
      _ = ∑ a : N, (ρ.character (t q * i a)⁻¹ * ρ.character (t q * i a)) * (f q * g q⁻¹) := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [val]
        rw [map_inv,hq,he]
        ring
      _ = _ := by rw [← Finset.sum_mul,irreducible_coset_orthogonality]
  change (∑ a, val a) / _ = _
  rw [← Equiv.sum_comp e val,Fintype.sum_prod_type,hc,Nat.cast_mul]
  simp only [hs,← Finset.mul_sum,characterPair]
  field_simp

include he hq in
theorem tensor_inflate_hom {W U : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (σ : ComplexRep Q W) (τ : ComplexRep Q U) :
    Module.finrank ℂ (ComplexRep.IntertwiningMap (ρ.tprod (σ.comp π)) (ρ.tprod (τ.comp π))) =
      Module.finrank ℂ (σ.IntertwiningMap τ) := by
  apply Nat.cast_injective (R := ℂ)
  rw [hom_characterPair,hom_characterPair,ComplexRep.char_tensor,ComplexRep.char_tensor]
  exact tensor_inflate_pair i π t e he hq ρ τ.character σ.character

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

noncomputable def cosetIntersection (L K : Subgroup G) (x : G ⧸ K) :=
  MulAction.stabilizer L x

noncomputable def intersectionToRight (L K : Subgroup G) (x : G ⧸ K) :
    cosetIntersection L K x →* K :=
  restrictionIsotropy L.subtype K (fun _ _ => rfl) x

omit [Fintype G] in
theorem intersectionToRight_val (L K : Subgroup G) (x : G ⧸ K) (a : cosetIntersection L K x) :
    (intersectionToRight L K x a).val = x.out⁻¹ * a.val.val * x.out :=
  restrictionIsotropy_apply _ _ _ _ _

noncomputable def cosetSummand (L K : Subgroup G) [Fintype L] [Fintype K]
    {l k : ℕ} (R : L →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ) (x : G ⧸ K) :=
  Module.finrank ℂ (ComplexRep.IntertwiningMap ((matrixRep R).comp (cosetIntersection L K x).subtype)
    (matrixRep (S.comp (intersectionToRight L K x))))

theorem induced_pair_mackey (L K : Subgroup G) [Fintype L] [Fintype K]
    [Fintype (G ⧸ L)] [Fintype (G ⧸ K)] [Fintype (DoubleCoset.Quotient (G := G) L.subtype.range K)]
    {l k : ℕ} (R : L →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ) :
    characterPair (cosetIndRep L R).character (cosetIndRep K S).character =
      (∑ o, cosetSummand L K R S (restrictionCoset L.subtype K (fun _ _ => rfl) o) : ℕ) := by
  classical
  let _ (x : G ⧸ K) := Fintype.ofFinite (L ⧸ MulAction.stabilizer L x)
  let _ (x : G ⧸ K) := Fintype.ofFinite (MulAction.stabilizer L x)
  rw [induced_characterPair,characterPair_comm,← hom_characterPair,
    mackey_restriction_finrank L.subtype K (fun _ _ => rfl)]
  rfl

theorem cosetSummand_identity (K : Subgroup G) [Fintype K] {l k : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ) (x : G ⧸ K) (hx : x.out ∈ K) :
    cosetSummand K K R S x = Module.finrank ℂ ((matrixRep R).IntertwiningMap (matrixRep S)) := by
  classical
  let J := cosetIntersection K K x
  let _ := Fintype.ofFinite J
  have hall (a : K) : a ∈ J := (coset_stabilizer_mem K.subtype K (fun _ _ => rfl) x a).mpr
    (K.mul_mem (K.mul_mem (K.inv_mem hx) a.property) hx)
  let e : J ≃ K := ⟨Subtype.val,fun a => ⟨a,hall a⟩,fun _ => rfl,fun _ => rfl⟩
  let s : K := ⟨x.out,hx⟩
  have he (a : J) : intersectionToRight K K x a = s⁻¹ * (e a) * s :=
    Subtype.ext (intersectionToRight_val _ _ _ _)
  apply Nat.cast_injective (R := ℂ)
  unfold cosetSummand
  rw [hom_characterPair,hom_characterPair]
  unfold characterPair
  rw [Fintype.card_congr e,← e.sum_comp (fun a => (matrixRep S).character a * (matrixRep R).character a⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change (matrixRep S).character (intersectionToRight K K x a) * (matrixRep R).character (e a)⁻¹ = _
  rw [he]
  simpa only [inv_inv] using congrArg (fun z => z * (matrixRep R).character (e a)⁻¹)
    ((matrixRep S).char_conj (e a) s⁻¹)

theorem induced_pair_same (K : Subgroup G) [Fintype K] [Fintype (G ⧸ K)] {l k : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin l) ℂ) (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ)
    (hoff : ∀ x : G ⧸ K, x.out ∉ K → cosetSummand K K R S x = 0) :
    characterPair (cosetIndRep K R).character (cosetIndRep K S).character =
      characterPair (matrixRep R).character (matrixRep S).character := by
  classical
  let _ : Fintype (DoubleCoset.Quotient (G := G) K.subtype.range K) := Fintype.ofFinite (Quotient _)
  let o₀ := DoubleCoset.mk K.subtype.range K 1
  let q := restrictionCoset K.subtype K (fun _ _ => rfl)
  have he (o) : (q o).out ∈ K ↔ o₀ = o := by
    conv_rhs => rhs; rw [← restrictionCoset_rep K.subtype K (fun _ _ => rfl) o]
    change _ ↔ DoubleCoset.mk _ _ 1 = DoubleCoset.mk _ _ _
    rw [DoubleCoset.eq]
    constructor
    · intro h
      exact ⟨1,K.subtype.range.one_mem,_,h,by simp [q]⟩
    · rintro ⟨_,⟨a,rfl⟩,b,hb,h⟩
      rw [h]
      simpa using K.mul_mem a.property hb
  rw [induced_pair_mackey,Finset.sum_eq_single o₀,cosetSummand_identity K R S _ ((he o₀).mpr rfl),
    hom_characterPair,characterPair_comm]
  · intro o _ ho
    exact hoff _ (fun h => ho ((he o).mp h).symm)
  · exact fun h => False.elim (h (Finset.mem_univ _))

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

variable {A G : Type} [Group A] [Group G] (i : A →* G) (K : Subgroup G)

noncomputable abbrev restrictionAction : MulAction A (G ⧸ K) := MulAction.compHom _ i

noncomputable def pullIntersection (x : G ⧸ K) : Subgroup A :=
  let _ := restrictionAction i K
  MulAction.stabilizer A x

theorem mem_pullIntersection (x : G ⧸ K) (a : A) :
    a ∈ pullIntersection i K x ↔ x.out⁻¹ * i a * x.out ∈ K := by
  let _ := restrictionAction i K
  exact coset_stabilizer_mem i K (fun _ _ => rfl) x a

noncomputable def pullRight (x : G ⧸ K) : pullIntersection i K x →* K :=
  let _ := restrictionAction i K
  restrictionIsotropy i K (fun _ _ => rfl) x

theorem pullRight_val (x : G ⧸ K) (a : pullIntersection i K x) :
    (pullRight i K x a).val = x.out⁻¹ * i a.val * x.out := by
  let _ := restrictionAction i K
  exact restrictionIsotropy_apply i K (fun _ _ => rfl) x a

noncomputable def pullSummand {l k : ℕ} (R : A →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ) (x : G ⧸ K) :=
  Module.finrank ℂ (ComplexRep.IntertwiningMap ((matrixRep R).comp (pullIntersection i K x).subtype)
    (matrixRep (S.comp (pullRight i K x))))

noncomputable def pullCoset (o : DoubleCoset.Quotient (G := G) i.range K) : G ⧸ K :=
  let _ := restrictionAction i K
  restrictionCoset i K (fun _ _ => rfl) o

theorem pullCoset_rep (o : DoubleCoset.Quotient (G := G) i.range K) :
    DoubleCoset.mk i.range K (pullCoset i K o).out = o := by
  let _ := restrictionAction i K
  exact restrictionCoset_rep i K (fun _ _ => rfl) o

theorem restricted_induced_pair {D : Type} [Group D] [Fintype D] [Fintype G]
    (j : D →* G) (L : Subgroup D) [Fintype L] [Fintype (D ⧸ L)] [Fintype (G ⧸ K)]
    [Fintype (DoubleCoset.Quotient (G := G) (j.comp L.subtype).range K)] {a b : ℕ}
    (P : L →* Matrix.GeneralLinearGroup (Fin a) ℂ) (Q : K →* Matrix.GeneralLinearGroup (Fin b) ℂ) :
    characterPair (cosetIndRep L P).character (ComplexRep.character ((cosetIndRep K Q).comp j)) =
      (∑ o, pullSummand (j.comp L.subtype) K P Q (pullCoset (j.comp L.subtype) K o) : ℕ) := by
  classical
  let f := j.comp L.subtype
  let _ := restrictionAction f K
  let _ (x : G ⧸ K) := Fintype.ofFinite (L ⧸ MulAction.stabilizer L x)
  let _ (x : G ⧸ K) := Fintype.ofFinite (MulAction.stabilizer L x)
  rw [induced_characterPair,characterPair_comm,← hom_characterPair]
  exact congrArg Nat.cast (mackey_restriction_finrank f K (fun _ _ => rfl) Q (matrixRep P))

theorem pullSummand_fixed [Fintype A] {a b : ℕ}
    (P : A →* Matrix.GeneralLinearGroup (Fin a) ℂ) (Q : K →* Matrix.GeneralLinearGroup (Fin b) ℂ)
    (x : G ⧸ K) (t : G) (ht : QuotientGroup.mk t = x)
    (f : A →* K) (hf : ∀ a, (f a).val = t⁻¹ * i a * t) :
    (pullSummand i K P Q x : ℂ) = characterPair ((matrixRep Q).character ∘ f) (matrixRep P).character := by
  classical
  let s : K := ⟨t⁻¹ * x.out,QuotientGroup.eq.mp (ht.trans (QuotientGroup.out_eq' x).symm)⟩
  have he : x.out = t * s.val := (mul_inv_cancel_left _ _).symm
  have hj (a : A) : x.out⁻¹ * i a * x.out = (s⁻¹ * f a * s).val := by
    change _ = s.val⁻¹ * (f a).val * s.val
    rw [he,hf]
    group
  let J := pullIntersection i K x
  let _ := Fintype.ofFinite J
  let e : J ≃ A := ⟨Subtype.val,fun a => ⟨a,(mem_pullIntersection i K x a).mpr
    ((hj a).symm ▸ (s⁻¹ * f a * s).property)⟩,fun _ => rfl,fun _ => rfl⟩
  unfold pullSummand
  rw [hom_characterPair]
  unfold characterPair
  rw [Fintype.card_congr e,← e.sum_comp (fun a => ((matrixRep Q).character ∘ f) a * (matrixRep P).character a⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change (matrixRep Q).character (pullRight i K x a) * (matrixRep P).character (e a)⁻¹ = _
  rw [show pullRight i K x a = s⁻¹ * f (e a) * s from Subtype.ext ((pullRight_val _ _ _ _).trans (hj _))]
  simpa only [inv_inv,Function.comp_apply] using congrArg (fun z => z * (matrixRep P).character (e a)⁻¹)
    ((matrixRep Q).char_conj (f (e a)) s⁻¹)

theorem pullCoset_eq_of_fixed (t : G) (f : A →* K) (hf : ∀ a, (f a).val = t⁻¹ * i a * t) :
    pullCoset i K (DoubleCoset.mk i.range K t) = QuotientGroup.mk t := by
  let o := DoubleCoset.mk i.range K t
  let x := pullCoset i K o
  have hh : DoubleCoset.mk i.range K t = DoubleCoset.mk i.range K x.out := (pullCoset_rep i K o).symm
  rw [DoubleCoset.eq] at hh
  obtain ⟨_,⟨a,rfl⟩,b,hb,hx⟩ := hh
  change x = QuotientGroup.mk t
  rw [← QuotientGroup.out_eq' x,eq_comm,QuotientGroup.eq,hx]
  rw [← mul_assoc,← mul_assoc,← hf]
  exact K.mul_mem (f a).property hb

end Critical.Gaetz
