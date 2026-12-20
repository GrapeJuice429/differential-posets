import TowerPencil

/-!
# Polynomial Smith obstructions

A nonzero off-diagonal coefficient forces a unit among the polynomial
diagonal entries. Specializing at zero rules out nontrivial content.
In rank two, the remaining entry makes the integer module cyclic.
-/

noncomputable section
namespace Critical.Pencil
open Module Polynomial
open scoped Classical

variable {I J M : Type} [Fintype I] [Fintype J] [AddCommGroup M]
  {b : Basis I ℤ M} {T : Module.End ℤ M} {P : J → ℤ[X]}

omit [Fintype J] in
theorem divisibility (L : (I → ℤ[X]) →ₗ[ℤ[X]] (J → ℤ[X]))
    {R : Type} [CommRing R] (φ : ℤ[X] →+* R) (a : R) (y : I → ℤ[X])
    (h : ∀ i, a ∣ φ (y i)) (j : J) : a ∣ φ (L y j) := by
  rw [← expand (Pi.basisFun ℤ I) y,map_sum,Finset.sum_apply,map_sum]
  apply Finset.dvd_sum
  intro i _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,_root_.map_mul]
  exact dvd_mul_of_dvd_left (h i) _

omit [Fintype J] in
theorem min_factor (hc : ∀ i j, P i ∣ P j ∨ P j ∣ P i) (s : Finset J)
    (hs : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, P i ∣ P j := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; exact ⟨i,by simp,by simp⟩
    obtain ⟨k,hk,hk'⟩ := ih h
    rcases hc i k with h|h
    · refine ⟨i,by simp,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact dvd_refl _
      exact h.trans (hk' _ hj)
    refine ⟨k,Finset.mem_insert_of_mem hk,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h
    exact hk' _ hj

variable (U V : (I → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X]))
    (hUV : ∀ y j, U (pencil b T y) j = P j * V y j)

theorem card_eq (U : (I → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X])) :
    Fintype.card I = Fintype.card J := by
  simpa only [finrank_fintype_fun_eq_card] using U.finrank_eq

include hUV in
theorem unit_entry (hc : ∀ i j, P i ∣ P j ∨ P j ∣ P i)
    {i j : I} (hij : i ≠ j) (hne : b.repr (T (b i)) j ≠ 0) :
    ∃ k, P k ∣ 1 := by
  have hn : Nonempty J := Fintype.card_pos_iff.mp
    ((card_eq U) ▸ Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩))
  obtain ⟨k,_,hk⟩ := min_factor hc _ (Finset.univ_nonempty (α := J))
  have h (l : I) : P k ∣ pencil b T (constant b (b i)) l := by
    let y := pencil b T (constant b (b i))
    have hy (t : J) : P k ∣ U y t := by
      rw [show U y t = _ from hUV _ t]
      exact dvd_mul_of_dvd_left (hk _ (Finset.mem_univ t)) _
    have hh : P k ∣ U.symm (U y) l :=
      divisibility U.symm.toLinearMap (RingHom.id _) _ _ hy _
    rwa [U.symm_apply_apply] at hh
  have hj := h j
  rw [pencil_const,Pi.sub_apply,Pi.smul_apply,constant_basis,Pi.single_eq_of_ne hij.symm,
    smul_zero,zero_sub,constant_apply,dvd_neg] at hj
  have hc' := eq_C_of_natDegree_le_zero
    ((natDegree_le_of_dvd hj (C_ne_zero.mpr hne)).trans (le_of_eq (natDegree_C _)))
  have hi := h i
  rw [pencil_const,Pi.sub_apply,Pi.smul_apply,constant_basis,Pi.single_eq_same,
    smul_eq_mul,mul_one,constant_apply,hc'] at hi
  obtain ⟨f,hf⟩ := hi
  have he := congrArg (fun p : ℤ[X] => p.coeff 1) hf
  simp only [coeff_sub,coeff_X_one,coeff_C_succ,sub_zero,coeff_C_mul] at he
  exact ⟨k,by rw [hc']; exact ⟨C (f.coeff 1),by rw [← _root_.map_mul,← he,map_one]⟩⟩

/-- A pencil with a nonzero off-diagonal entry cannot have an integral
polynomial Smith form when the endomorphism has a nonunit common divisor. -/
theorem content_obstruction (h : PolynomialSmith T) {i j : I} (hij : i ≠ j)
    (hne : b.repr (T (b i)) j ≠ 0) (a : ℤ)
    (ha : ∀ x l, a ∣ b.repr (T x) l) : a ∣ 1 := by
  obtain ⟨J,hJ,P,hc,hs⟩ := h
  obtain ⟨U,V,hUV⟩ := hs I b
  obtain ⟨k,f,hf⟩ := unit_entry U V hUV hc hij hne
  have he (y : I → ℤ[X]) (l : I) : a ∣ (pencil b T y l).eval 0 := by
    rw [← expand b y,map_sum,Finset.sum_apply,eval_finset_sum]
    apply Finset.dvd_sum
    intro t _
    rw [map_smul,pencil_const,Pi.smul_apply,smul_eq_mul,eval_mul]
    apply dvd_mul_of_dvd_right
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eval_sub,eval_mul,eval_X,zero_mul,
      zero_sub,constant_apply,eval_C,dvd_neg]
    exact ha _ _
  obtain ⟨y,hy⟩ := V.surjective (Pi.single k f)
  have hh : a ∣ (U (pencil b T y) k).eval 0 :=
    divisibility U.toLinearMap (evalRingHom 0) _ _ (he y) k
  rwa [hUV,hy,Pi.single_eq_same,← hf,eval_one] at hh

/-- In rank two the unit factor leaves a single polynomial generator. -/
theorem cyclic_of_two (h : PolynomialSmith T) (h₂ : Fintype.card I = 2)
    {i j : I} (hij : i ≠ j) (hne : b.repr (T (b i)) j ≠ 0) :
    ∃ v : M, ∀ x, ∃ f : ℤ[X], aeval T f v = x := by
  obtain ⟨J,hJ,P,hc,hs⟩ := h
  obtain ⟨U,V,hUV⟩ := hs I b
  obtain ⟨k,f,hf⟩ := unit_entry U V hUV hc hij hne
  have hcard : Fintype.card J = 2 := (card_eq U).symm.trans h₂
  obtain ⟨s,t,hst,he⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset J).card = 2 by simpa using hcard)
  obtain ⟨l,hkl,hall⟩ : ∃ l, k ≠ l ∧ ∀ j, j = k ∨ j = l := by
    have h (j : J) : j = s ∨ j = t := by
      have := Finset.mem_univ j
      rwa [he,Finset.mem_insert,Finset.mem_singleton] at this
    rcases h k with rfl|rfl
    · exact ⟨t,hst,h⟩
    · exact ⟨s,hst.symm,fun j => (h j).symm⟩
  let v := U.symm (Pi.single l 1)
  refine ⟨contract b T v,fun x => ?_⟩
  let y := U (constant b x)
  obtain ⟨z,hz⟩ := V.surjective (Pi.single k (f * y k))
  have hu : pencil b T z + y l • v = constant b x := by
    apply U.injective
    rw [map_add,map_smul,show U v = Pi.single l 1 from U.apply_symm_apply _]
    funext j
    rw [Pi.add_apply,hUV,hz,Pi.smul_apply,smul_eq_mul]
    rcases hall j with rfl|rfl
    · rw [Pi.single_eq_same,Pi.single_eq_of_ne hkl,← mul_assoc,← hf,one_mul,mul_zero,add_zero]
    · rw [Pi.single_eq_same,Pi.single_eq_of_ne hkl.symm,mul_zero,zero_add,mul_one]
  have hh := congrArg (contract b T) hu
  rw [map_add,contract_pencil,zero_add,contract_smul,contract_const] at hh
  exact ⟨y l,hh⟩

end Critical.Pencil
