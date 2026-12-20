import Mathlib.RingTheory.Nakayama
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# From prime-local intertwiners to integral cokernels

We work with integer maps throughout. A map between lattices of the same rank
which spans modulo `p` admits an inverse up to multiplication by a number
congruent to one modulo `p`. Such pairs pass to cokernels. We patch on finite
torsion subgroups and compare the free ranks separately, so the argument also
applies to singular specializations.
-/

noncomputable section
namespace Critical
open Module LinearMap Submodule
open scoped Pointwise

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- A presentation valid modulo `m`. The case `m = 0` denotes actual surjectivity. -/
def SpansMod (m : ℤ) (f : A →ₗ[ℤ] B) : Prop :=
  ∀ y, ∃ x z, f x + m • z = y

/-- Integer maps becoming mutually inverse up to a unit at `m`. -/
def EquivalentAt (m : ℤ) (A B : Type) [AddCommGroup A] [AddCommGroup B] : Prop :=
  ∃ (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] A) (d : ℤ), m ∣ d - 1 ∧
    (∀ x, g (f x) = d • x) ∧ (∀ y, f (g y) = d • y)

theorem prime_not_dvd_congr_one {p : ℕ} (hp : p.Prime) {d : ℤ}
    (hd : (p : ℤ) ∣ d - 1) : ¬ (p : ℤ) ∣ d := by
  intro h
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (by simpa using dvd_sub h hd)

theorem congr_one_ne_zero {m d : ℤ} (hm : ¬ m ∣ 1) (hd : m ∣ d - 1) : d ≠ 0 := by
  rintro rfl
  exact hm (by simpa using hd)

theorem SpansMod.clear [Module.Finite ℤ B] {m : ℤ} {f : A →ₗ[ℤ] B} (hf : SpansMod m f) :
    ∃ d : ℤ, m ∣ d - 1 ∧ ∀ y, ∃ x, f x = d • y := by
  have H : (⊤ : Submodule ℤ B) ≤ LinearMap.range f ⊔ (Ideal.span {m}) • (⊤ : Submodule ℤ B) := by
    intro y _
    obtain ⟨x,z,h⟩ := hf y
    exact mem_sup.mpr ⟨f x, ⟨x,rfl⟩, m • z,
      Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_refl m)) mem_top, h⟩
  obtain ⟨d, hd, h⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl H
  exact ⟨d, Ideal.mem_span_singleton.mp hd,
    fun y => h (smul_mem_pointwise_smul y d ⊤ mem_top)⟩

theorem rank_nullity [Module.Finite ℤ A] (f : A →ₗ[ℤ] B) :
    finrank ℤ (LinearMap.range f) + finrank ℤ (LinearMap.ker f) = finrank ℤ A := by
  have h := congrArg Cardinal.toNat f.rank_range_add_rank_ker
  rw [Cardinal.toNat_add (rank_lt_aleph0 _ _) (rank_lt_aleph0 _ _)] at h
  exact h

theorem injective_of_scaled_right_inverse [Module.Finite ℤ A] [Module.Free ℤ A]
    [Module.Finite ℤ B] [Module.Free ℤ B] {f : A →ₗ[ℤ] B} {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ y, ∃ x, f x = d • y) (hr : finrank ℤ A = finrank ℤ B) :
    Function.Injective f := by
  let j := (LinearMap.lsmul ℤ B d).codRestrict (LinearMap.range f) hf
  have hj : Function.Injective j := fun x y h =>
    LinearMap.lsmul_injective (M := B) hd (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hj
  rw [← LinearMap.ker_eq_bot]
  by_contra h
  have H := Submodule.one_le_finrank_iff.mpr h
  have := rank_nullity f
  omega

theorem SpansMod.inverse [Module.Finite ℤ A] [Module.Free ℤ A]
    [Module.Finite ℤ B] [Module.Free ℤ B] {f : A →ₗ[ℤ] B} {m : ℤ}
    (hf : SpansMod m f) (hm : ¬ m ∣ 1) (hr : finrank ℤ A = finrank ℤ B) :
    Function.Injective f ∧ ∃ (g : B →ₗ[ℤ] A) (d : ℤ), m ∣ d - 1 ∧
      (∀ x, g (f x) = d • x) ∧ (∀ y, f (g y) = d • y) := by
  obtain ⟨d,hd,h⟩ := hf.clear
  have hi := injective_of_scaled_right_inverse (congr_one_ne_zero hm hd) h hr
  let j := (LinearMap.lsmul ℤ B d).codRestrict (LinearMap.range f) h
  obtain ⟨g,hg⟩ := Module.projective_lifting_property f.rangeRestrict j (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  have hfg : ∀ y, f (g y) = d • y := fun y => congrArg Subtype.val (LinearMap.congr_fun hg y)
  exact ⟨hi, g, d, hd, fun x => hi (by rw [hfg, map_smul]), hfg⟩

theorem EquivalentAt.symm {m : ℤ} (h : EquivalentAt m A B) : EquivalentAt m B A := by
  obtain ⟨f,g,d,hd,hgf,hfg⟩ := h
  exact ⟨g,f,d,hd,hfg,hgf⟩

/-- Pass a pair of integral intertwiners to the two cokernels. -/
theorem equivalentAt_cokernel {m : ℤ} (T : Module.End ℤ A) (S : Module.End ℤ B)
    {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] A} {d : ℤ} (hd : m ∣ d - 1)
    (hgf : ∀ x, g (f x) = d • x) (hfg : ∀ y, f (g y) = d • y)
    (hf : ∀ x, f (T x) = S (f x)) (hg : ∀ y, g (S y) = T (g y)) :
    EquivalentAt m (A ⧸ LinearMap.range T) (B ⧸ LinearMap.range S) := by
  have h₁ : LinearMap.range T ≤ (LinearMap.range S).comap f := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x, (hf x).symm⟩
  have h₂ : LinearMap.range S ≤ (LinearMap.range T).comap g := by
    rintro _ ⟨y,rfl⟩
    exact ⟨g y, (hg y).symm⟩
  refine ⟨mapQ _ _ f h₁, mapQ _ _ g h₂, d, hd, ?_, ?_⟩
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x => rw [mapQ_apply, mapQ_apply, hgf, Submodule.Quotient.mk_smul]
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ y => rw [mapQ_apply, mapQ_apply, hfg, Submodule.Quotient.mk_smul]

theorem SpansMod.cokernel [Module.Finite ℤ A] [Module.Free ℤ A]
    [Module.Finite ℤ B] [Module.Free ℤ B] {f : A →ₗ[ℤ] B} {m : ℤ}
    (hf : SpansMod m f) (hm : ¬ m ∣ 1) (hr : finrank ℤ A = finrank ℤ B)
    (T : Module.End ℤ A) (S : Module.End ℤ B) (ht : ∀ x, f (T x) = S (f x)) :
    EquivalentAt m (A ⧸ LinearMap.range T) (B ⧸ LinearMap.range S) := by
  obtain ⟨hi,g,d,hd,hgf,hfg⟩ := hf.inverse hm hr
  apply equivalentAt_cokernel T S hd hgf hfg ht
  intro y
  apply hi
  rw [hfg, ht, hfg, map_smul]

theorem kill_of_coprime {a b : ℤ} (h : IsCoprime a b) {x : A}
    (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  obtain ⟨u,v,huv⟩ := h
  calc
    x = (u * a + v * b) • x := by rw [huv, one_smul]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, ha, hb, smul_zero, smul_zero, add_zero]

theorem prime_coprime_int {p : ℕ} (hp : p.Prime) {d : ℤ}
    (h : ¬ (p : ℤ) ∣ d) : IsCoprime (p : ℤ) d := by
  rwa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd, ← Int.natCast_dvd]

theorem smul_zero_of_dvd {a b : ℤ} (hab : a ∣ b) {x : A} (hx : a • x = 0) :
    b • x = 0 := by
  obtain ⟨c,rfl⟩ := hab
  rw [mul_comm, mul_smul, hx, smul_zero]

private theorem patch_injections (h : ∀ p : ℕ, p.Prime → EquivalentAt p A B)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ f : A →ₗ[ℤ] B, ∀ p ∈ s, ∀ x : A, (p : ℤ) • x = 0 → f x = 0 → x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨f,hf⟩ := ih hs'
    obtain ⟨g,l,d,hd,hlg,_⟩ := h p hp
    let k : ℤ := ∏ q ∈ s, (q : ℤ)
    have hk : ¬ (p : ℤ) ∣ k := by
      intro hpk
      obtain ⟨q,hq,hpq⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finset_prod_iff
        (fun q : ℕ => (q : ℤ))).mp hpk
      exact hps ((Nat.prime_dvd_prime_iff_eq hp (hs' q hq)).mp
        (Int.natCast_dvd_natCast.mp hpq) ▸ hq)
    refine ⟨(p : ℤ) • f + k • g, ?_⟩
    intro q hq x hx he
    simp only [LinearMap.add_apply, LinearMap.smul_apply] at he
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [← map_smul, hx, map_zero, zero_add] at he
      have hg := kill_of_coprime (prime_coprime_int hp hk)
        (show (q : ℤ) • g x = 0 by rw [← map_smul, hx, map_zero]) he
      apply kill_of_coprime (prime_coprime_int hp (prime_not_dvd_congr_one hp hd)) hx
      rw [← hlg, hg, map_zero]
    · have hqk : (q : ℤ) ∣ k := Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)) hq
      have hqp : ¬ (q : ℤ) ∣ (p : ℤ) := by
        rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (hs' q hq) hp]
        exact fun e => hps (e ▸ hq)
      rw [← map_smul g, smul_zero_of_dvd hqk hx, map_zero, add_zero] at he
      apply hf q hq x hx
      exact kill_of_coprime (prime_coprime_int (hs' q hq) hqp)
        (by rw [← map_smul, hx, map_zero]) he

private theorem finite_injection [Finite A] (h : ∀ p : ℕ, p.Prime → EquivalentAt p A B) :
    ∃ f : A →ₗ[ℤ] B, Function.Injective f := by
  obtain ⟨f,hf⟩ := patch_injections h (Nat.card A).primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  refine ⟨f, LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_⟩
  intro x hx
  by_contra hne
  have ho : addOrderOf x ≠ 1 := fun he => hne (by
    simpa [he] using addOrderOf_nsmul_eq_zero x)
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd ho
  have hpc := dvd_trans hpx (addOrderOf_dvd_natCard x)
  have hps := Nat.mem_primeFactors.mpr ⟨hp, hpc, Nat.card_pos.ne'⟩
  obtain ⟨k,hk⟩ := hpx
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun he => (addOrderOf_pos x).ne' <|
    by rw [hk,he,mul_zero])
  have hlt : k < addOrderOf x := by
    rw [hk]
    exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk0)
  have hkill := hf p hps (k • x)
    (by rw [natCast_zsmul, ← mul_smul, ← hk, addOrderOf_nsmul_eq_zero])
    (by rw [map_nsmul, hx, smul_zero])
  exact hlt.not_ge (Nat.le_of_dvd hk0 (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill))

theorem finite_equiv_of_local [Finite A] [Finite B]
    (h : ∀ p : ℕ, p.Prime → EquivalentAt p A B) : Nonempty (A ≃ₗ[ℤ] B) := by
  obtain ⟨f,hf⟩ := finite_injection h
  obtain ⟨g,hg⟩ := finite_injection (fun p hp => (h p hp).symm)
  have hc := le_antisymm (Nat.card_le_card_of_injective f hf) (Nat.card_le_card_of_injective g hg)
  exact ⟨LinearEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩)⟩

theorem map_torsion (f : A →ₗ[ℤ] B) :
    ∀ x ∈ torsion ℤ A, f x ∈ torsion ℤ B := by
  intro x hx
  obtain ⟨a,ha⟩ := (mem_torsion_iff x).mp hx
  refine (mem_torsion_iff (f x)).mpr ⟨a, ?_⟩
  change (a : ℤ) • f x = 0
  rw [← map_smul]
  change (a : ℤ) • x = 0 at ha
  rw [ha,map_zero]

theorem EquivalentAt.torsion {m : ℤ} (h : EquivalentAt m A B) :
    EquivalentAt m (torsion ℤ A) (torsion ℤ B) := by
  obtain ⟨f,g,d,hd,hgf,hfg⟩ := h
  exact ⟨f.restrict (map_torsion f), g.restrict (map_torsion g), d, hd,
    fun x => Subtype.ext (hgf x), fun y => Subtype.ext (hfg y)⟩

theorem EquivalentAt.freePart {m : ℤ} (h : EquivalentAt m A B) :
    EquivalentAt m (A ⧸ Submodule.torsion ℤ A) (B ⧸ Submodule.torsion ℤ B) := by
  obtain ⟨f,g,d,hd,hgf,hfg⟩ := h
  refine ⟨mapQ _ _ f (fun x hx => map_torsion f x hx),
    mapQ _ _ g (fun y hy => map_torsion g y hy), d, hd, ?_, ?_⟩
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x => rw [mapQ_apply, mapQ_apply, hgf, Submodule.Quotient.mk_smul]
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ y => rw [mapQ_apply, mapQ_apply, hfg, Submodule.Quotient.mk_smul]

theorem EquivalentAt.rank_le [Module.Finite ℤ B] [NoZeroSMulDivisors ℤ A] {m : ℤ}
    (h : EquivalentAt m A B) (hm : ¬ m ∣ 1) : finrank ℤ A ≤ finrank ℤ B := by
  obtain ⟨f,g,d,hd,hgf,_⟩ := h
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y hxy
  apply LinearMap.lsmul_injective (congr_one_ne_zero hm hd)
  simp only [LinearMap.lsmul_apply, ← hgf, hxy]

theorem split_torsion (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    Nonempty ((torsion ℤ A × (A ⧸ torsion ℤ A)) ≃ₗ[ℤ] A) := by
  obtain ⟨f,hf⟩ := Module.projective_lifting_property _ LinearMap.id (torsion ℤ A).mkQ_surjective
  exact ⟨lequivProdOfRightSplitExact (torsion ℤ A).injective_subtype
    (by rw [range_subtype, ker_mkQ]) hf⟩

/-- Prime-by-prime comparison for arbitrary finitely generated abelian groups. -/
theorem equiv_of_local [Module.Finite ℤ A] [Module.Finite ℤ B]
    (h : ∀ p : ℕ, p.Prime → EquivalentAt p A B) : Nonempty (A ≃ₗ[ℤ] B) := by
  letI := Module.finite_of_fg_torsion (torsion ℤ A) torsion_isTorsion
  letI := Module.finite_of_fg_torsion (torsion ℤ B) torsion_isTorsion
  obtain ⟨e⟩ := finite_equiv_of_local (fun p hp => (h p hp).torsion)
  have hf := (h 2 Nat.prime_two).freePart
  have hn := (Nat.prime_iff_prime_int.mp Nat.prime_two).not_dvd_one
  let E := LinearEquiv.ofFinrankEq _ _
    (le_antisymm (hf.rank_le hn) (hf.symm.rank_le hn))
  obtain ⟨eA⟩ := split_torsion A
  obtain ⟨eB⟩ := split_torsion B
  exact ⟨eA.symm.trans ((e.prodCongr E).trans eB)⟩

end Critical
