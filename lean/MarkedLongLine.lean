import MarkedParity
import MarkedRealization

/-!
# A cyclic target forcing a line with at least three points

For every positive multiple of four, the Gram group of order its square
can be cyclic. In any such example some rank-two element covers at least
three rank-one elements. The assertion uses only the abstract group
isomorphism, irrespective of the pairing or the choice of generator.
-/

namespace TorsionRealization
open Small Matrix Differential
open scoped Classical
noncomputable section

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  [DecidableEq P] [DecidableEq V] {D : Matrix V P ℤ} {C : Matrix B V ℤ}
  {r d : ℕ} (h : Prefix r D C)

theorem cyclic_long_line (hd : 0 < d) (hd4 : 4 ∣ d)
    (e : TorCok (C * Cᵀ) ≃+ ZMod (d ^ 2)) :
    ∃ v, 3 ≤ ((ofPrefix h).line v).card := by
  by_contra! hshort
  have short : ∀ v, ((ofPrefix h).line v).card ≤ 2 := fun v => Nat.le_of_lt_succ (hshort v)
  letI : NeZero d := ⟨hd.ne'⟩
  have hc : Nat.card (TorCok C) = d := by
    have he := gram_card C h.injective
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,ZMod.card] at he
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp he.symm
  obtain ⟨g,hg⟩ := e.surjective 1
  obtain ⟨x,rfl⟩ := toG_surjective C h.injective g
  let u : fractions d C := ⟨x,(fractions_iff d C h.injective x).mpr
    (by rw [← hc]; exact card_nsmul_eq_zero')⟩
  let z := numerator d C u
  have ha := (solution_kernel_iff h d _).mpr (numerator_mem d C u)
  obtain ⟨w,hw⟩ := (ha.even_lift short hd4 (AddMonoidHom.id _) z (fun _ => rfl)).2
  obtain ⟨m,hm⟩ : Even (d^2) :=
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hd4)).pow_of_ne_zero (by decide)
  have hx : m • gramForm C h.injective (toG C h.injective x) (toG C h.injective x) = 0 := by
    have he := intVec_dot z z
    rw [show intVec z = d • (x : V → ℚ) from intVec_numerator d C u,
      smul_dotProduct,dotProduct_smul] at he
    change _ = ((∑ i, z i * z i : ℤ) : ℚ) at he
    have hm' : (d:ℚ)^2 = (m:ℚ)+m := by exact_mod_cast hm
    rw [hw,Int.cast_add,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← sq,hm',add_mul] at he
    rw [gramForm_toG,latticeForm_apply,← map_nsmul,nsmul_eq_mul]
    apply (qz_zero_iff _).mpr
    refine ⟨w,?_⟩
    linarith
  have hz : m • toG C h.injective x = 0 := by
    apply (gramMarked C h.injective).detect_zero
    intro y
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective (e y)
    have hy : y = k • toG C h.injective x :=
      e.injective (by rw [map_zsmul,hg,zsmul_eq_mul,mul_one,hk])
    change gramForm C h.injective _ y = 0
    rw [hy,map_zsmul,map_nsmul,AddMonoidHom.nsmul_apply,hx,smul_zero]
  have hm0 := congrArg e hz
  rw [map_nsmul,hg,map_zero,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at hm0
  have hd2 : 0 < d^2 := pow_pos hd _
  have := Nat.le_of_dvd (by omega : 0 < m) hm0
  omega

/-- The obstruction stated directly for the underlying order. -/
theorem cyclic_three_covers {p : ℕ → ℕ} {X : Type*} [PartialOrder X]
    (o : Ordinary r p X) (hd : 0 < d) (hd4 : 4 ∣ d)
    (e : GramGroup o ≃+ ZMod (d ^ 2)) :
    ∃ (x : X) (a : Fin 3 ↪ X), o.height x = 2 ∧
      ∀ i, o.height (a i) = 1 ∧ a i ⋖ x := by
  obtain ⟨v,hv⟩ := cyclic_long_line (ordinary_prefix o) hd hd4 e
  let s := (ofPrefix (ordinary_prefix o)).line v
  obtain ⟨j⟩ : Nonempty (Fin 3 ↪ s) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact hv)
  let k : s ↪ X := (Function.Embedding.subtype _).trans ⟨o.level 1, o.injective 1⟩
  refine ⟨o.level 2 v,j.trans k,o.height_level 2 v,fun i => ⟨o.height_level 1 _,?_⟩⟩
  have hmem : (j i).val ∈ (ofPrefix (ordinary_prefix o)).line v := (j i).property
  rw [Diagram.mem_line,mem_star_iff] at hmem
  change o.level 1 (j i).val ⋖ o.level 2 v
  simpa [upZ,incidence] using hmem

theorem cyclic_example_long_line (hd : 0 < d) (hd4 : 4 ∣ d) :
    ∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (GramGroup o ≃+ ZMod (d^2)) ∧
      ∃ (x : X) (a : Fin 3 ↪ X), o.height x = 2 ∧
        ∀ i, o.height (a i) = 1 ∧ a i ⋖ x := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨r,p,X,po,o,⟨e⟩⟩ := (gram_torsion_iff (ZMod (d^2))).mpr
    ⟨inferInstance,d,by rw [Nat.card_eq_fintype_card,ZMod.card,sq]⟩
  exact ⟨r,p,X,po,o,⟨e⟩,cyclic_three_covers o hd hd4 e⟩

end
end TorsionRealization
