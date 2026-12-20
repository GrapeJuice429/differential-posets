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
import TowerUyarColors

open Critical

namespace Critical.Gaetz

variable {n k : ℕ} (c : Fin n → Fin k) (e : Fin (n+1) → Fin k) (p : Equiv.Perm (Fin (n+1)))
    (h : ∀ i, e (p i.castSucc) = c i)

include h in
noncomputable def edgeFiberOther {l : Fin k} (hn : e (p (Fin.last n)) ≠ l) :
    {i // c i = l} ≃ {i // e i = l} := by
  let f (i : {i // c i = l}) : {i // e i = l} := ⟨p i.val.castSucc,(h i.val).trans i.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    exact Subtype.ext (Fin.castSucc_injective _ (p.injective (congrArg Subtype.val hab)))
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := p.surjective y
    cases z using Fin.lastCases with
    | last => exact False.elim (hn hy)
    | cast i => exact ⟨⟨i,(h i).symm.trans hy⟩,rfl⟩

noncomputable def edgeFiberLast {m : ℕ} (a : Fin m ≃ {i // c i = e (p (Fin.last n))}) :
    Fin (m+1) ≃ {i // e i = e (p (Fin.last n))} := by
  let f : Fin (m+1) → {i // e i = e (p (Fin.last n))} :=
    Fin.lastCases ⟨p (Fin.last n),rfl⟩ (fun u => ⟨p (a u).val.castSucc,(h _).trans (a u).property⟩)
  apply Equiv.ofBijective f
  constructor
  · intro u v huv
    cases u using Fin.lastCases <;> cases v using Fin.lastCases
    · rfl
    · rename_i v
      exact False.elim (Fin.castSucc_ne_last (a v).val (p.injective (by simpa only [f,Fin.lastCases_castSucc,Fin.lastCases_last] using congrArg Subtype.val huv)).symm)
    · rename_i u
      exact False.elim (Fin.castSucc_ne_last (a u).val (p.injective (by simpa only [f,Fin.lastCases_castSucc,Fin.lastCases_last] using congrArg Subtype.val huv)))
    · rename_i u v
      exact congrArg Fin.castSucc (a.injective (Subtype.ext (Fin.castSucc_injective _
        (p.injective (by simpa [f] using congrArg Subtype.val huv)))))
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := p.surjective y
    cases z using Fin.lastCases with
    | last => exact ⟨Fin.last m,by simp [f]⟩
    | cast i =>
      let u : {i // c i = e (p (Fin.last n))} := ⟨i,(h _).symm.trans hy⟩
      exact ⟨(a.symm u).castSucc,Subtype.ext (by simp [f,u])⟩

theorem fiberLast_cast {m : ℕ} (a : Fin m ≃ {i // c i = e (p (Fin.last n))}) (u : Fin m) :
    (edgeFiberLast c e p h a u.castSucc).val = p (a u).val.castSucc := by
  change (Fin.lastCases (motive := fun _ => {i // e i = e (p (Fin.last n))}) _ _ u.castSucc).val = _
  rw [Fin.lastCases_castSucc]

theorem fiberLast_last {m : ℕ} (a : Fin m ≃ {i // c i = e (p (Fin.last n))}) :
    (edgeFiberLast c e p h a (Fin.last m)).val = p (Fin.last n) := by
  change (Fin.lastCases (motive := fun _ => {i // e i = e (p (Fin.last n))}) _ _ (Fin.last m)).val = _
  rw [Fin.lastCases_last]

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] {n k : ℕ} (d : Fin k → ℕ)
    (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)

noncomputable def extensionTrace (c : Fin n → Fin k) (v : colorStabilizer H c) : ℂ :=
  Matrix.trace (colorExtension d R c v)

theorem tensorEntry_cast {j l : Fin k} (hj : j = l) (a : H)
    (u v : Fin (d j)) (x y : Fin (d l)) (hu : u.val = x.val) (hv : v.val = y.val) :
    (↑(R j a) : Matrix _ _ ℂ) u v = (↑(R l a) : Matrix _ _ ℂ) x y := by
  subst l
  rw [Fin.ext hu,Fin.ext hv]

theorem extensionTrace_insert (c : Fin n → Fin k) (e : Fin (n+1) → Fin k)
    (v : colorStabilizer H c) (w : colorStabilizer H e) (p : Equiv.Perm (Fin (n+1)))
    (hc : ∀ i, e (p i.castSucc) = c i)
    (ha : ∀ i, w.val.left (p i.castSucc) = v.val.left i)
    (hl : w.val.left (p (Fin.last n)) = 1)
    (hp : ∀ i : Fin n, w.val.right.symm (p i.castSucc) = p (v.val.right.symm i).castSucc)
    (hq : w.val.right.symm (p (Fin.last n)) = p (Fin.last n)) :
    extensionTrace d R e w = d (e (p (Fin.last n))) * extensionTrace d R c v := by
  classical
  let X := ColorBasis d e
  let A (i : Fin (n+1)) := Fin (d (e (p i)))
  let E₁ : X ≃ ((i : Fin (n+1)) → A i) := (Equiv.piCongrLeft (fun j => Fin (d (e j))) p).symm
  let E₂ := (Fin.snocEquiv A).symm
  let E₃ : ((i : Fin n) → A i.castSucc) ≃ ColorBasis d c :=
    Equiv.piCongrRight fun i => finCongr (congrArg d (hc i))
  let E := E₁.trans (E₂.trans (Equiv.prodCongr (Equiv.refl _) E₃))
  have ev (x : X) (i : Fin n) : ((E x).2 i).val = (x (p i.castSucc)).val := by
    change ((Equiv.piCongrLeft (fun j => Fin (d (e j))) p).symm x i.castSucc).val = _
    rfl
  let F (c' : Fin n → Fin k) (z : colorStabilizer H c') (x : ColorBasis d c') :=
    tensorEntry d R c' z.val.left x (colorBasisPerm d c' z x)
  have he (x : X) :
      tensorEntry d R e w.val.left x (colorBasisPerm d e w x) = F c v (E x).2 := by
    unfold tensorEntry
    rw [← Equiv.prod_comp p (fun j => (↑(R (e j) (w.val.left j)) : Matrix _ _ ℂ)
      (x j) (colorBasisPerm d e w x j)),Fin.prod_univ_castSucc]
    have last : (↑(R (e (p (Fin.last n))) (w.val.left (p (Fin.last n)))) : Matrix _ _ ℂ)
        (x (p (Fin.last n))) (colorBasisPerm d e w x (p (Fin.last n))) = 1 := by
      have hh : colorBasisPerm d e w x (p (Fin.last n)) = x (p (Fin.last n)) := Fin.ext
        (show (x (w.val.right.symm (p (Fin.last n)))).val = _ by rw [hq])
      simp [hl,hh]
    rw [last,mul_one]
    apply Finset.prod_congr rfl
    intro i _
    rw [ha]
    apply tensorEntry_cast d R (hc i) _ _ _ _ _ (ev x i).symm
    change (x (w.val.right.symm (p i.castSucc))).val = ((E x).2 (v.val.right.symm i)).val
    rw [hp,ev]
  change (∑ x : X, tensorEntry d R e w.val.left x (colorBasisPerm d e w x)) = _ * ∑ x, F c v x
  simp_rw [he]
  rw [E.sum_comp (fun z => F c v z.2),Fintype.sum_prod_type]
  simp [A]

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] {n k : ℕ} (c : Fin n → Fin k) (e : Fin (n+1) → Fin k)

def colorStdIncl := (stdIncl H n).comp (colorStabilizer H c).subtype

theorem colorStdIncl_base (a : Fin n → H) :
    colorStdIncl (H := H) c (baseToColor c a) = SemidirectProduct.inl (baseIncl H n a) := by
  apply SemidirectProduct.ext
  · rfl
  · exact (permIncl n).map_one

noncomputable def edgeBaseIntersection (x : Wreath H (n+1) ⧸ colorStabilizer H e) :
    (Fin n → H) →* pullIntersection (colorStdIncl (H := H) c) (colorStabilizer H e) x :=
  (baseToColor c).codRestrict _ (fun a =>
    (mem_pullIntersection (colorStdIncl (H := H) c) (colorStabilizer H e) x _).mpr (by
      rw [colorStdIncl_base,wreath_conjugate_base]
      exact fun _ => rfl))

variable [Fintype H]

theorem edge_pair_off (χ : Fin k ≃ IrreducibleCharacter H) {l m : ℕ}
    (P : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (Q : colorStabilizer H e →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (u v : ℂ) (hP : ∀ a, (matrixRep P).character (baseToColor c a) = u * (tensorCharacter (χ ∘ c)).val a)
    (hQ : ∀ a, (matrixRep Q).character (baseToColor e a) = v * (tensorCharacter (χ ∘ e)).val a)
    (x : Wreath H (n+1) ⧸ colorStabilizer H e)
    (hne : e ∘ x.out.right.symm ∘ Fin.castSucc ≠ c) :
    pullSummand (colorStdIncl (H := H) c) (colorStabilizer H e) P Q x = 0 := by
  classical
  let f := colorStdIncl (H := H) c
  let K := colorStabilizer H e
  let i := edgeBaseIntersection c e x
  let s := x.out
  let w := (χ ∘ e) ∘ s.right.symm
  let χ' := tensorCharacter w
  apply hom_zero_of_base_chars i _ _ (tensorCharacter (χ ∘ c)) (tensorCharacter (w ∘ Fin.castSucc))
    u (v * charDegree (w (Fin.last n))) hP
  · intro a
    change (matrixRep Q).character (pullRight f K x (i a)) = _
    let z := baseIncl H n a
    have he : pullRight f K x (i a) = baseToColor e ((wreathAction H _ s.right⁻¹) (s.left⁻¹*z*s.left)) :=
      by
        apply Subtype.ext
        rw [pullRight_val]
        change s⁻¹ * colorStdIncl c (baseToColor c a) * s = _
        rw [colorStdIncl_base]
        exact wreath_conjugate_base s z
    rw [he,hQ,tensorCharacter_permute]
    have hc : χ'.val (s.left⁻¹ * z * s.left) = χ'.val z := by
      obtain ⟨_,σ,_,hσ⟩ := unpackIrrep χ'
      rw [hσ]
      simpa using (matrixRep σ).char_conj z s.left⁻¹
    change v * χ'.val (s.left⁻¹*z*s.left) = _
    rw [hc,tensorCharacter_remove_last]
    ring
  · intro h
    exact hne (funext fun j => χ.injective (congrFun (tensorCharacter_injective h) j))

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] [Fintype H] {k n : ℕ}
    (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))

include hR in
theorem wreathYoung_irreducible (Y : DiagramsAt k n) :
    (matrixRep (wreathYoungMatrix H d R Y)).IsIrreducible := by
  classical
  let _ := wreathFintype H n
  let c := slotColor Y
  let K := colorStabilizer H c
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (Wreath H n ⧸ K)
  let _ : Finite (wreathModelSpace H d Y) := by unfold wreathModelSpace; infer_instance
  let M := stabilizerYoungModel H d R Y
  let P := basedMatrix M
  let B := matrixRep (wreathYoungMatrix H d R Y)
  let _ := stabilizerYoung_irreducible d R χ hR Y
  have hP : (matrixRep P).character = M.character :=
    funext fun a => (matrixRep_character _ _).trans (based_trace _ _)
  have hB : B.character = (cosetIndRep K P).character :=
    funext fun a => (matrixRep_character _ _).trans (based_trace (wreathYoungRep H d R Y) a)
  have hoff (x : Wreath H n ⧸ K) (hx : x.out ∉ K) : cosetSummand K K P P x = 0 := by
    apply color_pair_off c c χ P P _ _ (stabilizer_base_char d R χ hR Y)
      (stabilizer_base_char d R χ hR Y)
    intro he
    exact hx fun j => by simpa using (congrFun he (x.out.right j)).symm
  have hdim : Module.finrank ℂ (B.IntertwiningMap B) = 1 := by
    apply Nat.cast_injective (R := ℂ)
    rw [hom_characterPair,hB,induced_pair_same K P P hoff,hP,← hom_characterPair]
    exact congrArg Nat.cast (ComplexRep.IsIrreducible.finrank_intertwiningMap_self M)
  exact irrep_of_end_one B hdim

end Critical.Gaetz

namespace Critical.Gaetz

variable {k n : ℕ}

def addedCell (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (l : Fin k) :=
  (∀ i, i ≠ l → Y.val i = Z.val i) ∧ Y.val l ≤ Z.val l ∧
    (Z.val l).cells.card = (Y.val l).cells.card + 1

theorem fiber_profile {m : ℕ} (f : Fin m → Fin k) (l : Fin k) :
    Fintype.card {i // f i = l} = ∑ i, if f i = l then 1 else 0 := by
  classical
  simp [Fintype.card_subtype]

theorem match_profile (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1))
    (p : Equiv.Perm (Fin (n+1))) (hc : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i)
    (l : Fin k) : (Z.val l).cells.card = (Y.val l).cells.card + if slotColor Z (p (Fin.last n)) = l then 1 else 0 := by
  have hh (m : ℕ) (T : DiagramsAt k m) :
      (T.val l).cells.card = ∑ i, if slotColor T i = l then 1 else 0 := by
    rw [← fiber_profile,← Fintype.card_congr (fiberSlots T l),Fintype.card_fin]
  rw [hh _ Z,hh _ Y,← Equiv.sum_comp p (fun i => if slotColor Z i = l then (1:ℕ) else 0),
    Fin.sum_univ_castSucc]
  simp only [hc]

theorem match_of_addedCell (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (j : Fin k)
    (hj : addedCell Y Z j) : ∃ p : Equiv.Perm (Fin (n+1)), ∀ i, slotColor Z (p i.castSucc) = slotColor Y i := by
  classical
  let c := slotColor Y
  let e := slotColor Z
  let f : Fin (n+1) → Fin k := Fin.lastCases j c
  have hcard (l : Fin k) : Fintype.card {i // f i = l} = Fintype.card {i // e i = l} := by
    rw [← Fintype.card_congr (fiberSlots Z l),Fintype.card_fin,fiber_profile,Fin.sum_univ_castSucc]
    have hs : (∑ i, if c i = l then 1 else 0) = (Y.val l).cells.card := by
      rw [← fiber_profile,← Fintype.card_congr (fiberSlots Y l),Fintype.card_fin]
    simp only [f,Fin.lastCases_castSucc,Fin.lastCases_last,hs]
    by_cases h : j = l
    · subst l; simpa using hj.2.2.symm
    · simpa [h] using congrArg (fun T : YoungDiagram => T.cells.card) (hj.1 l (Ne.symm h))
  let a (l : Fin k) := Fintype.equivOfCardEq (hcard l)
  let p := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv e))
  refine ⟨p,fun i => ?_⟩
  exact ((a _ ⟨i.castSucc,rfl⟩).property).trans (Fin.lastCases_castSucc i)

theorem match_last_unique (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1))
    (p q : Equiv.Perm (Fin (n+1))) (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i)
    (hq : ∀ i, slotColor Z (q i.castSucc) = slotColor Y i) :
    slotColor Z (p (Fin.last n)) = slotColor Z (q (Fin.last n)) := by
  by_contra hn
  have h := (match_profile Y Z p hp _).symm.trans (match_profile Y Z q hq (slotColor Z (p (Fin.last n))))
  simp [Ne.symm hn] at h

open scoped Classical in
theorem diagramEdges_match (d : Fin k → ℕ) (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1))
    (p : Equiv.Perm (Fin (n+1))) (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i) :
    let j := slotColor Z (p (Fin.last n))
    diagramEdges d Y Z = if (∀ l, l ≠ j → Y.val l = Z.val l) ∧ Y.val j ≤ Z.val j then (d j : ℂ) else 0 := by
  classical
  let j := slotColor Z (p (Fin.last n))
  unfold diagramEdges
  rw [Finset.sum_eq_single j]
  · have hh := match_profile Y Z p hp j
    simp [j] at hh
    simp [j,hh]
  · intro l _ hl
    have hh := match_profile Y Z p hp l
    change (Z.val l).cells.card = (Y.val l).cells.card + (if j = l then 1 else 0) at hh
    rw [if_neg (Ne.symm hl)] at hh
    have hn : (Z.val l).cells.card ≠ (Y.val l).cells.card + 1 := by omega
    simp [hn]
  · simp

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] {n k : ℕ} (c : Fin n → Fin k) (e : Fin (n+1) → Fin k)
    (p : Equiv.Perm (Fin (n+1))) (hc : ∀ i, e (p i.castSucc) = c i)

def edgeTransport : colorStabilizer H c →* colorStabilizer H e := by
  let t : Wreath H (n+1) := SemidirectProduct.inr p⁻¹
  let f := (MulAut.conj t⁻¹).toMonoidHom.comp (colorStdIncl (H := H) c)
  apply f.codRestrict
  intro v
  change t⁻¹ * stdIncl H n v.val * (t⁻¹)⁻¹ ∈ _
  rw [inv_inv,color_intersection]
  intro i
  change e (p (v.val.right i).castSucc) = e (p i.castSucc)
  rw [hc,hc,v.property]

theorem edgeTransport_right (v : colorStabilizer H c) (i : Fin (n+1)) :
    (edgeTransport c e p hc v).val.right (p i) = p (extendPerm v.val.right i) := by
  change p.symm.symm (((extendPerm v.val.right) (p.symm.symm.symm (p i)))) = _
  simp

theorem edgeTransport_invRight (v : colorStabilizer H c) (i : Fin (n+1)) :
    (edgeTransport c e p hc v).val.right.symm (p i) = p ((extendPerm v.val.right).symm i) := by
  apply (edgeTransport c e p hc v).val.right.injective
  rw [Equiv.apply_symm_apply,edgeTransport_right,Equiv.apply_symm_apply]

theorem edgeTransport_left (v : colorStabilizer H c) (i : Fin (n+1)) :
    (edgeTransport c e p hc v).val.left (p i) = baseIncl H n v.val.left i := by
  let t : Wreath H (n+1) := SemidirectProduct.inr p⁻¹
  change (t⁻¹ * stdIncl H n v.val * (t⁻¹)⁻¹).left (p i) = _
  rw [inv_inv,show t⁻¹ = SemidirectProduct.inr p by simp [t]]
  change (1 * (wreathAction H _ p (baseIncl H n v.val.left)) * (wreathAction H (n+1) (p * permIncl n v.val.right) 1) : Fin (n+1) → H) (p i) = _
  rw [map_one,mul_one,one_mul]
  change baseIncl H n v.val.left (p.symm (p i)) = _
  rw [p.symm_apply_apply]

theorem edgeTransport_trace (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (v : colorStabilizer H c) : extensionTrace d R e (edgeTransport c e p hc v) =
      d (e (p (Fin.last n))) * extensionTrace d R c v := by
  apply extensionTrace_insert d R c e v _ p hc
  · intro i
    rw [edgeTransport_left]
    simp [baseIncl]
  · rw [edgeTransport_left]
    simp [baseIncl]
  · intro i
    rw [edgeTransport_invRight]
    simp [extendPerm]
  · rw [edgeTransport_invRight]
    simp [extendPerm]

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] [Fintype H] {k n : ℕ}

noncomputable def extensionRep (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (c : Fin n → Fin k) : ComplexRep (colorStabilizer H c) (ColorBasis d c → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp (colorExtension d R c)

theorem colorInd_pair (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (c : Fin n → Fin k) {l m : ℕ}
    (P : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (Q : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (f g : ColorPerms c → ℂ)
    (hP : ∀ a, (matrixRep P).character a = (extensionRep d R c).character a * f (colorBlockPerm c a))
    (hQ : ∀ a, (matrixRep Q).character a = (extensionRep d R c).character a * g (colorBlockPerm c a)) :
    let _ := wreathFintype H n
    let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H c)
    characterPair (cosetIndRep _ P).character (cosetIndRep _ Q).character = characterPair f g := by
  classical
  let _ := wreathFintype H n
  let K := colorStabilizer H c
  let _ := Fintype.ofFinite K
  let E := extensionRep d R c
  let i := baseToColor (H := H) c
  let π := colorBlockPerm (H := H) c
  let t := liftColorPerm (H := H) c
  let e := colorGroupFactors (H := H) c
  have he (q : ColorPerms c) (a : Fin n → H) : e (q,a) = t q * i a := rfl
  have hq (q : ColorPerms c) (a : Fin n → H) : π (e (q,a)) = q := by
    rw [he,map_mul,colorBlockPerm_lift,show π (i a) = 1 from rfl,mul_one]
  let _ : ComplexRep.IsIrreducible (E.comp i) := baseColor_simple d R χ hR c
  have hb (a : Fin n → H) : E.character (i a) = (tensorCharacter (χ ∘ c)).val a :=
    (tensorColor_character d R c a).trans (Finset.prod_congr rfl fun j _ => (hR _ _).symm)
  let _ := Fintype.ofFinite (Wreath H n ⧸ K)
  change characterPair (cosetIndRep K P).character (cosetIndRep K Q).character = _
  rw [induced_pair_same K P Q,funext hP,funext hQ]
  · exact tensor_inflate_pair i π t e he hq E f g
  · intro x hx
    apply color_pair_off c c χ P Q (f 1) (g 1)
    · intro a
      rw [hP]
      exact (congrArg (fun z => z * f 1) (hb a)).trans (mul_comm _ _)
    · intro a
      rw [hQ]
      exact (congrArg (fun z => z * g 1) (hb a)).trans (mul_comm _ _)
    · intro hh
      exact hx fun j => by simpa using (congrFun hh (x.out.right j)).symm

theorem colorInd_pair_zero_of_ne {c e : Fin n → Fin k} (Y Z : DiagramsAt k n)
    (a : ∀ j, Fin (Y.val j).cells.card ≃ {i // c i = j})
    (b : ∀ j, Fin (Z.val j).cells.card ≃ {i // e i = j})
    (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j h, (χ j).val h = Matrix.trace (↑(R j h) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    {l m : ℕ} (P : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (Q : colorStabilizer H e →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (hP : ∀ v, (matrixRep P).character v = (extensionRep d R c).character v *
      fiberProductChar Y c a (colorBlockPerm c v))
    (hQ : ∀ v, (matrixRep Q).character v = (extensionRep d R e).character v *
      fiberProductChar Z e b (colorBlockPerm e v))
    (hc : c = e) (hne : Y ≠ Z) :
    let _ := wreathFintype H n
    let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H c)
    let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H e)
    characterPair (cosetIndRep _ P).character (cosetIndRep _ Q).character = 0 := by
  subst e
  exact (colorInd_pair d R χ hR c P Q _ _ hP hQ).trans (fiberProductChar_orthogonal Y Z c a b hne)

theorem slotColor_eq_of_orbit (Y Z : DiagramsAt k n) (p : Equiv.Perm (Fin n))
    (h : slotColor Z ∘ p = slotColor Y) : slotColor Y = slotColor Z := by
  classical
  have hm (j : Fin k) : (Y.val j).cells.card = (Z.val j).cells.card := by
    let e : {i // slotColor Y i = j} ≃ {i // slotColor Z i = j} :=
      p.subtypeEquiv (fun i => by rw [← congrFun h i]; rfl)
    simpa using Fintype.card_congr (((fiberSlots Y j).trans e).trans (fiberSlots Z j).symm)
  let C (m : Fin k → ℕ) (hn : ∑ j, m j = n) (i : Fin n) : Fin k :=
    ((Fintype.equivFinOfCardEq (α := Σ j, Fin (m j))
      (by simpa only [Fintype.card_sigma,Fintype.card_fin] using hn)).symm i).1
  change C _ Y.property = C _ Z.property
  congr 1
  · exact funext hm
  · exact Y.property

omit [Fintype H] in
theorem stabilizerYoung_char (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (Y : DiagramsAt k n) (g : colorStabilizer H (slotColor Y)) :
    (matrixRep (basedMatrix (stabilizerYoungModel H d R Y))).character g =
      (extensionRep d R (slotColor Y)).character g *
      fiberProductChar Y (slotColor Y) (fiberSlots Y) (colorBlockPerm (slotColor Y) g) := by
  rw [matrixRep_character,based_trace]
  unfold stabilizerYoungModel
  rw [ComplexRep.char_tensor,Pi.mul_apply,allBlocks_character]
  rfl

theorem wreathYoung_separated (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y Z : DiagramsAt k n)
    (h : Nonempty ((matrixRep (wreathYoungMatrix H d R Y)).Equiv (matrixRep (wreathYoungMatrix H d R Z)))) :
    Y = Z := by
  classical
  let _ := wreathFintype H n
  let c := slotColor Y
  let e := slotColor Z
  let L := colorStabilizer H c
  let K := colorStabilizer H e
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (Wreath H n ⧸ L)
  let _ := Fintype.ofFinite (Wreath H n ⧸ K)
  let P := basedMatrix (stabilizerYoungModel H d R Y)
  let Q := basedMatrix (stabilizerYoungModel H d R Z)
  let B (T : DiagramsAt k n) := matrixRep (wreathYoungMatrix H d R T)
  have he (T : DiagramsAt k n) : (B T).character = (wreathYoungRep H d R T).character := by
    let _ : Finite (wreathModelSpace H d T) := by unfold wreathModelSpace; infer_instance
    exact funext fun v => (matrixRep_character _ _).trans (based_trace _ _)
  let _ : (B Y).IsIrreducible := wreathYoung_irreducible d R χ hR Y
  have hon : characterPair (cosetIndRep L P).character (cosetIndRep K Q).character = 1 := by
    change characterPair (wreathYoungRep H d R Y).character (wreathYoungRep H d R Z).character = _
    rw [← he,← he,← ComplexRep.char_iso h.some,← hom_characterPair]
    exact_mod_cast ComplexRep.IsIrreducible.finrank_intertwiningMap_self (B Y)
  by_contra hn
  apply one_ne_zero (α := ℂ)
  rw [← hon]
  by_cases hc : c = e
  · exact colorInd_pair_zero_of_ne Y Z (fiberSlots Y) (fiberSlots Z) d R χ hR P Q
      (stabilizerYoung_char d R Y) (stabilizerYoung_char d R Z) hc hn
  · let _ : Fintype (DoubleCoset.Quotient (G := Wreath H n) L.subtype.range K) := Fintype.ofFinite (Quotient _)
    rw [induced_pair_mackey]
    apply Nat.cast_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro o _
    apply color_pair_off c e χ P Q _ _ (stabilizer_base_char d R χ hR Y) (stabilizer_base_char d R χ hR Z)
    intro hm
    exact hc (slotColor_eq_of_orbit Y Z _ hm)

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

variable {k n : ℕ}

noncomputable def edgeYoungFactor (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (j : Fin k)
    (hm : ∀ l, (Z.val l).cells.card = (Y.val l).cells.card + if j = l then 1 else 0)
    (l : Fin k) (v : Equiv.Perm {i // slotColor Y i = l}) : ℂ :=
  let q := (fiberSlots Y l).symm.permCongr v
  if h : j = l then
    (youngCharacter (⟨Z.val l,by simpa [h] using hm l⟩ : YoungShapes ((Y.val l).cells.card + 1))).val
      (permIncl _ q)
  else
    (youngCharacter (⟨Z.val l,by simpa [h] using hm l⟩ : YoungShapes (Y.val l).cells.card)).val q

theorem pair_relabel {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B] (e : A ≃* B)
    (a b : B → ℂ) : characterPair (a ∘ e) (b ∘ e) = characterPair a b := by
  unfold characterPair
  simp only [Function.comp_apply,map_inv,Fintype.card_congr e.toEquiv]
  exact congrArg (fun z : ℂ => z / Fintype.card B) (e.toEquiv.sum_comp (fun g => a g * b g⁻¹))

theorem pair_irreducible {G : Type} [Group G] [Fintype G] (a b : IrreducibleCharacter G) :
    characterPair a.val b.val = if a = b then 1 else 0 := by
  unfold characterPair
  rw [character_orthogonal_sum]
  split_ifs <;> simp [Fintype.card_ne_zero]

theorem pair_restricted_young {m : ℕ} (T : YoungShapes m) (U : YoungShapes (m+1)) :
    characterPair ((youngCharacter U).val ∘ permIncl m) (youngCharacter T).val =
      if T.val ≤ U.val then 1 else 0 := by
  rw [← symmetric_branching T U]
  unfold characterPair branching
  simp only [Function.comp_apply,char_inverse,mul_comm]

theorem edgeYoungFactor_pair (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (j : Fin k)
    (hm : ∀ l, (Z.val l).cells.card = (Y.val l).cells.card + if j = l then 1 else 0) (l : Fin k) :
    characterPair (edgeYoungFactor Y Z j hm l) (fun v =>
      (youngCharacter (⟨Y.val l,rfl⟩ : YoungShapes (Y.val l).cells.card)).val ((fiberSlots Y l).symm.permCongr v))
      = if (if j = l then Y.val l ≤ Z.val l else Y.val l = Z.val l) then 1 else 0 := by
  let T : YoungShapes (Y.val l).cells.card := ⟨Y.val l,rfl⟩
  let e := (fiberSlots Y l).symm.permCongrHom
  by_cases h : j = l
  · let U : YoungShapes ((Y.val l).cells.card+1) := ⟨Z.val l,by simpa [h] using hm l⟩
    rw [show edgeYoungFactor Y Z j hm l = ((youngCharacter U).val ∘ permIncl _) ∘ e from
      funext fun v => by simp [edgeYoungFactor,h,U,e]]
    simp only [if_pos h]
    exact (pair_relabel e ((youngCharacter U).val ∘ permIncl _) (youngCharacter T).val).trans
      (pair_restricted_young T U)
  · let U : YoungShapes (Y.val l).cells.card := ⟨Z.val l,by simpa [h] using hm l⟩
    rw [show edgeYoungFactor Y Z j hm l = (youngCharacter U).val ∘ e from
      funext fun v => by simp [edgeYoungFactor,h,U,e]]
    simp only [if_neg h]
    refine (pair_relabel e (youngCharacter U).val (youngCharacter T).val).trans ((pair_irreducible _ _).trans ?_)
    congr 1
    exact propext ((youngCharacter_injective _).eq_iff.trans (Subtype.ext_iff.trans eq_comm))

theorem pair_product {I : Type} [Fintype I] {F : I → Type} [∀ i, Group (F i)]
    [∀ i, Fintype (F i)] [t : Fintype ((i : I) → F i)]
    (a b : (i : I) → F i → ℂ) :
    characterPair (fun x : (i : I) → F i => ∏ i, a i (x i)) (fun x => ∏ i, b i (x i)) =
      ∏ i, characterPair (a i) (b i) := by
  classical
  let t' : Fintype ((i : I) → F i) := Pi.instFintype
  obtain rfl : t = t' := Subsingleton.elim _ _
  unfold characterPair
  simp only [← Finset.prod_mul_distrib,Pi.inv_apply,Finset.prod_div_distrib,Fintype.card_pi,Nat.cast_prod]
  rw [Fintype.prod_sum]

theorem edgeYoungProduct_pair (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (j : Fin k)
    (hm : ∀ l, (Z.val l).cells.card = (Y.val l).cells.card + if j = l then 1 else 0) :
    characterPair (fun p : ColorPerms (slotColor Y) => ∏ l, edgeYoungFactor Y Z j hm l (p l))
      (blockProductChar Y) = if (∀ l, l ≠ j → Y.val l = Z.val l) ∧ Y.val j ≤ Z.val j then 1 else 0 := by
  let b (l : Fin k) (v : Equiv.Perm {i // slotColor Y i = l}) :=
    (youngCharacter (⟨Y.val l,rfl⟩ : YoungShapes (Y.val l).cells.card)).val ((fiberSlots Y l).symm.permCongr v)
  refine (pair_product (edgeYoungFactor Y Z j hm) b).trans ?_
  have h (l : Fin k) := edgeYoungFactor_pair Y Z j hm l
  change (∏ l, characterPair (edgeYoungFactor Y Z j hm l) (b l)) = _
  simp only [b,h,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one]
  congr 1
  apply propext
  constructor
  · intro hh
    exact ⟨fun l hl => by simpa [Ne.symm hl] using hh l,by simpa using hh j⟩
  · rintro ⟨hh,hj⟩ l
    by_cases h' : j = l
    · subst l; simpa using hj
    · simpa [h'] using hh l (Ne.symm h')

end Critical.Gaetz

namespace Critical.Gaetz

theorem relabeledYoung_resize {F : Type} {m n : ℕ} (T : YoungDiagram)
    (hm : T.cells.card = m) (hn : T.cells.card = n) (a : Fin m ≃ F) (b : Fin n ≃ F)
    (p : Equiv.Perm F) :
    (youngCharacter (⟨T,hm⟩ : YoungShapes m)).val (a.symm.permCongr p) =
      (youngCharacter (⟨T,hn⟩ : YoungShapes n)).val (b.symm.permCongr p) := by
  obtain rfl : m = n := hm.symm.trans hn
  exact relabeledYoung_congr _ _ _ _

variable {H : Type} [Group H] {n k : ℕ} (c : Fin n → Fin k) (e : Fin (n+1) → Fin k)
    (p : Equiv.Perm (Fin (n+1))) (hc : ∀ i, e (p i.castSucc) = c i)

theorem edgeFiberOther_action {m : ℕ} {l : Fin k} (hn : e (p (Fin.last n)) ≠ l)
    (a : Fin m ≃ {i // c i = l}) (v : colorStabilizer H c) :
    (a.trans (edgeFiberOther c e p hc hn)).symm.permCongr
      (colorBlockPerm e (edgeTransport c e p hc v) l) =
      a.symm.permCongr (colorBlockPerm c v l) := by
  let b := a.trans (edgeFiberOther c e p hc hn)
  apply Equiv.ext
  intro u
  apply b.injective
  change b (b.symm _) = _
  rw [b.apply_symm_apply]
  apply Subtype.ext
  change (edgeTransport c e p hc v).val.right (p (a u).val.castSucc) =
    p (a (a.symm ((colorBlockPerm c v l) (a u)))).val.castSucc
  rw [a.apply_symm_apply,edgeTransport_right]
  simp [extendPerm]
  rfl

theorem edgeFiberLast_action {m : ℕ} (a : Fin m ≃ {i // c i = e (p (Fin.last n))})
    (v : colorStabilizer H c) :
    (edgeFiberLast c e p hc a).symm.permCongr
      (colorBlockPerm e (edgeTransport c e p hc v) (e (p (Fin.last n)))) =
      permIncl m (a.symm.permCongr (colorBlockPerm c v (e (p (Fin.last n))))) := by
  let b := edgeFiberLast c e p hc a
  let q := colorBlockPerm c v (e (p (Fin.last n)))
  apply Equiv.ext
  intro u
  apply b.injective
  change b (b.symm _) = _
  rw [b.apply_symm_apply]
  apply Subtype.ext
  change (edgeTransport c e p hc v).val.right (b u).val = (b (extendPerm (a.symm.permCongr q) u)).val
  cases u using Fin.lastCases with
  | last =>
    rw [show extendPerm (a.symm.permCongr q) (Fin.last m) = Fin.last m by simp [extendPerm]]
    rw [show (b (Fin.last m)).val = _ from fiberLast_last c e p hc a,edgeTransport_right]
    simp [extendPerm]
  | cast u =>
    rw [show extendPerm (a.symm.permCongr q) u.castSucc = ((a.symm.permCongr q) u).castSucc by simp [extendPerm]]
    change (edgeTransport c e p hc v).val.right (edgeFiberLast c e p hc a u.castSucc).val = _
    rw [fiberLast_cast,edgeTransport_right]
    change p (extendPerm v.val.right (a u).val.castSucc) = (edgeFiberLast c e p hc a _).val
    rw [fiberLast_cast]
    simp [extendPerm,Equiv.permCongr_apply]
    rfl

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] {k n : ℕ}

theorem coset_eq_of_word (e : Fin n → Fin k) (s t : Wreath H n)
    (h : ∀ i, e (s.right.symm i) = e (t.right.symm i)) :
    (QuotientGroup.mk s : Wreath H n ⧸ colorStabilizer H e) = QuotientGroup.mk t := by
  apply QuotientGroup.eq.mpr
  intro i
  exact (h (t.right i)).trans (congrArg e (t.right.symm_apply_apply i))

theorem doubleCoset_eq_of_coset {G : Type} [Group G] (L K : Subgroup G) {s t : G}
    (h : (QuotientGroup.mk s : G ⧸ K) = QuotientGroup.mk t) :
    DoubleCoset.mk L K s = DoubleCoset.mk L K t := by
  rw [DoubleCoset.eq]
  exact ⟨1,L.one_mem,_,QuotientGroup.eq.mp h,by simp⟩

variable [Fintype H]

theorem edgeMackey_single (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) {a b : ℕ}
    (P : colorStabilizer H (slotColor Y) →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (Q : colorStabilizer H (slotColor Z) →* Matrix.GeneralLinearGroup (Fin b) ℂ)
    (p : Equiv.Perm (Fin (n+1))) (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i)
    (hoff : ∀ x : Wreath H (n+1) ⧸ colorStabilizer H (slotColor Z),
      slotColor Z ∘ x.out.right.symm ∘ Fin.castSucc ≠ slotColor Y →
        pullSummand (colorStdIncl (H := H) (slotColor Y)) _ P Q x = 0) :
    let _ := wreathFintype H n
    let _ := wreathFintype H (n+1)
    let _ := Fintype.ofFinite (colorStabilizer H (slotColor Y))
    let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H (slotColor Y))
    let _ := Fintype.ofFinite (Wreath H (n+1) ⧸ colorStabilizer H (slotColor Z))
    characterPair (cosetIndRep _ P).character (ComplexRep.character ((cosetIndRep _ Q).comp (stdIncl H n))) =
      characterPair ((matrixRep Q).character ∘ edgeTransport (slotColor Y) (slotColor Z) p hp) (matrixRep P).character := by
  classical
  let _ := wreathFintype H n
  let _ := wreathFintype H (n+1)
  let c := slotColor Y
  let e := slotColor Z
  let L := colorStabilizer H c
  let K := colorStabilizer H e
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite (Wreath H n ⧸ L)
  let _ := Fintype.ofFinite (Wreath H (n+1) ⧸ K)
  let i := (stdIncl H n).comp L.subtype
  let _ : Fintype (DoubleCoset.Quotient (G := Wreath H (n+1)) i.range K) := Fintype.ofFinite (Quotient _)
  let t : Wreath H (n+1) := SemidirectProduct.inr p⁻¹
  let f := edgeTransport (H := H) c e p hp
  have hf (a : L) : (f a).val = t⁻¹ * i a * t := by change t⁻¹ * i a * (t⁻¹)⁻¹ = _; rw [inv_inv]
  let o₀ := DoubleCoset.mk i.range K t
  change characterPair _ _ = characterPair ((matrixRep Q).character ∘ f) _
  rw [restricted_induced_pair K (stdIncl H n) L P Q]
  rw [Finset.sum_eq_single o₀]
  · exact pullSummand_fixed i K P Q _ t (pullCoset_eq_of_fixed i K t f hf).symm f hf
  · intro o _ ho
    let x := pullCoset i K o
    apply hoff
    intro he
    have hh : ∀ a, e (p a) = e (x.out.right.symm a) := Fin.lastCases
      (match_last_unique Y Z p x.out.right.symm hp (congrFun he))
      (fun z => (hp z).trans (congrFun he z).symm)
    have hq : (QuotientGroup.mk t : Wreath H (n+1) ⧸ K) = QuotientGroup.mk x.out :=
      coset_eq_of_word e t x.out hh
    exact ho ((doubleCoset_eq_of_coset i.range K hq).trans (pullCoset_rep i K o)).symm
  · exact fun h => False.elim (h (Finset.mem_univ _))

end Critical.Gaetz

namespace Critical.Gaetz

open scoped Classical

variable {H : Type} [Group H] {n k : ℕ}

theorem transported_block_char (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (p : Equiv.Perm (Fin (n+1)))
    (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i)
    (v : colorStabilizer H (slotColor Y)) :
    let j := slotColor Z (p (Fin.last n))
    let w := edgeTransport (slotColor Y) (slotColor Z) p hp v
    blockProductChar Z (colorBlockPerm (slotColor Z) w) =
      ∏ l, edgeYoungFactor Y Z j (match_profile Y Z p hp) l (colorBlockPerm (slotColor Y) v l) := by
  let c := slotColor Y
  let e := slotColor Z
  let j := e (p (Fin.last n))
  let w := edgeTransport c e p hp v
  let hm := match_profile Y Z p hp
  change (∏ l, _) = ∏ l, _
  apply Finset.prod_congr rfl
  intro l _
  let a := fiberSlots Y l
  let b := fiberSlots Z l
  let q := colorBlockPerm e w l
  by_cases h : j = l
  · subst l
    have hc : (Z.val j).cells.card = (Y.val j).cells.card + 1 := by simpa [j,e] using hm j
    let B := edgeFiberLast c e p hp a
    refine (relabeledYoung_resize (Z.val j) rfl hc b B q).trans ?_
    change _ = edgeYoungFactor Y Z j hm j _
    rw [edgeYoungFactor,dif_pos rfl]
    rw [show B.symm.permCongr q = _ from edgeFiberLast_action c e p hp a v]
  · have hc : (Z.val l).cells.card = (Y.val l).cells.card := by
      change slotColor Z (p (Fin.last n)) ≠ l at h
      simpa [h] using hm l
    let B := a.trans (edgeFiberOther c e p hp h)
    refine (relabeledYoung_resize (Z.val l) rfl hc b B q).trans ?_
    rw [edgeYoungFactor,dif_neg h]
    rw [show B.symm.permCongr q = _ from edgeFiberOther_action c e p hp h a v]

theorem extensionRep_char_trace (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (c : Fin n → Fin k) (v : colorStabilizer H c) :
    (extensionRep d R c).character v = extensionTrace d R c v := Matrix.trace_toLin'_eq _

variable [Fintype H]

theorem edgeModel_pair (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (p : Equiv.Perm (Fin (n+1)))
    (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i) :
    let _ := wreathFintype H n
    let _ := Fintype.ofFinite (colorStabilizer H (slotColor Y))
    characterPair ((matrixRep (basedMatrix (stabilizerYoungModel H d R Z))).character ∘
      edgeTransport (slotColor Y) (slotColor Z) p hp)
      (matrixRep (basedMatrix (stabilizerYoungModel H d R Y))).character = diagramEdges d Y Z := by
  classical
  let _ := wreathFintype H n
  let c := slotColor Y
  let e := slotColor Z
  let K := colorStabilizer H c
  let _ := Fintype.ofFinite K
  let E := extensionRep d R c
  let i := baseToColor (H := H) c
  let π := colorBlockPerm (H := H) c
  let t := liftColorPerm (H := H) c
  let b := colorGroupFactors (H := H) c
  have he (q : ColorPerms c) (a : Fin n → H) : b (q,a) = t q * i a := rfl
  have hq (q : ColorPerms c) (a : Fin n → H) : π (b (q,a)) = q := by
    rw [he,map_mul,colorBlockPerm_lift,show π (i a) = 1 from rfl,mul_one]
  let _ : ComplexRep.IsIrreducible (E.comp i) := baseColor_simple d R χ hR c
  let j := e (p (Fin.last n))
  let F (q : ColorPerms c) := ∏ l, edgeYoungFactor Y Z j (match_profile Y Z p hp) l (q l)
  let f := edgeTransport (H := H) c e p hp
  let P := matrixRep (basedMatrix (stabilizerYoungModel H d R Y))
  let Q := matrixRep (basedMatrix (stabilizerYoungModel H d R Z))
  have hP : P.character = fun v => E.character v * blockProductChar Y (π v) :=
    funext (stabilizerYoung_char d R Y)
  have hQ : Q.character ∘ f = fun v => E.character v * ((d j : ℂ) * F (π v)) := by
    funext v
    rw [Function.comp_apply,stabilizerYoung_char]
    change (extensionRep d R e).character (f v) * blockProductChar Z (colorBlockPerm e (f v)) = _
    rw [extensionRep_char_trace,edgeTransport_trace,transported_block_char]
    change (d j * extensionTrace d R c v) * F (π v) = E.character v * (d j * F (π v))
    rw [extensionRep_char_trace]
    ring
  change characterPair (Q.character ∘ f) P.character = _
  rw [hQ,hP,tensor_inflate_pair i π t b he hq E (fun q => (d j : ℂ) * F q) (blockProductChar Y)]
  have hs : characterPair (fun q => (d j : ℂ) * F q) (blockProductChar Y) =
      (d j : ℂ) * characterPair F (blockProductChar Y) := by
    simp only [characterPair,mul_assoc,← Finset.mul_sum,mul_div_assoc]
  rw [hs,show characterPair F (blockProductChar Y) = _ from edgeYoungProduct_pair Y Z j _,
    diagramEdges_match d Y Z p hp]
  split_ifs <;> simp_all [j,e]

end Critical.Gaetz

namespace Critical.Gaetz

theorem wreathYoung_edges {H : Type} [Group H] [Fintype H] {k n : ℕ}
    (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) :
    (Module.finrank ℂ ((matrixRep (wreathYoungMatrix H d R Y)).IntertwiningMap
      ((matrixRep (wreathYoungMatrix H d R Z)).comp (stdIncl H n))) : ℂ) = diagramEdges d Y Z := by
  classical
  let _ := wreathFintype H n
  let _ := wreathFintype H (n+1)
  let c := slotColor Y
  let e := slotColor Z
  let L := colorStabilizer H c
  let K := colorStabilizer H e
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite (Wreath H n ⧸ L)
  let _ := Fintype.ofFinite (Wreath H (n+1) ⧸ K)
  let P := basedMatrix (stabilizerYoungModel H d R Y)
  let Q := basedMatrix (stabilizerYoungModel H d R Z)
  have he {m} (T : DiagramsAt k m) (g : Wreath H m) :
      (matrixRep (wreathYoungMatrix H d R T)).character g = (wreathYoungRep H d R T).character g := by
    let _ := wreathFintype H m
    let _ : Finite (wreathModelSpace H d T) := by unfold wreathModelSpace; infer_instance
    exact (matrixRep_character _ _).trans (based_trace _ _)
  rw [hom_characterPair,characterPair_comm]
  change characterPair _ (fun g => (matrixRep (wreathYoungMatrix H d R Z)).character (stdIncl H n g)) = _
  rw [funext (he Y)]
  simp_rw [he Z]
  change characterPair (cosetIndRep L P).character (ComplexRep.character ((cosetIndRep K Q).comp (stdIncl H n))) = _
  have hoff (x : Wreath H (n+1) ⧸ K) (hn : e ∘ x.out.right.symm ∘ Fin.castSucc ≠ c) :
      pullSummand (colorStdIncl (H := H) c) K P Q x = 0 :=
    edge_pair_off c e χ P Q _ _ (stabilizer_base_char d R χ hR Y) (stabilizer_base_char d R χ hR Z) x hn
  by_cases hm : ∃ p : Equiv.Perm (Fin (n+1)), ∀ i, e (p i.castSucc) = c i
  · obtain ⟨p,hp⟩ := hm
    exact (edgeMackey_single Y Z P Q p hp hoff).trans (edgeModel_pair d R χ hR Y Z p hp)
  · let i := (stdIncl H n).comp L.subtype
    let _ : Fintype (DoubleCoset.Quotient (G := Wreath H (n+1)) i.range K) := Fintype.ofFinite (Quotient _)
    rw [restricted_induced_pair K (stdIncl H n) L P Q]
    have hz (x : Wreath H (n+1) ⧸ K) : pullSummand i K P Q x = 0 :=
      hoff x fun he => hm ⟨_,congrFun he⟩
    have hs : (∑ o, pullSummand i K P Q (pullCoset i K o)) = 0 := Finset.sum_eq_zero fun o _ => hz _
    rw [hs,Nat.cast_zero]
    symm
    unfold diagramEdges
    apply Finset.sum_eq_zero
    intro l _
    exact if_neg fun h => hm (match_of_addedCell Y Z l h)

theorem standard_wreath_branching (H : Type) [Group H] [Fintype H] : WreathBranching H := by
  obtain ⟨k,χ,d,R,hd,hR,hs⟩ := enumerate_base_models H
  apply wreath_branching_of_models H d (fun _ Y => wreathYoungDegree H d Y)
    (fun _ Y => wreathYoungMatrix H d R Y) hd
  · exact fun _ => wreathYoung_irreducible d R χ hR
  · exact fun _ => wreathYoung_separated d R χ hR
  · exact fun n _ σ hσ => wreathYoungModels_complete H d R hs n
      (wreathYoung_irreducible d R χ hR) (wreathYoung_separated d R χ hR) σ hσ
  · exact fun _ => wreathYoung_edges d R χ hR

end Critical.Gaetz
