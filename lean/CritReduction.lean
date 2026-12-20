import CritDiagonal
import CritAdapt

/-!
# Reduction of integer presentations

We compute reductions modulo arbitrary positive integers in Smith coordinates.
The count of units is the minimum of the ranks over prime fields, equivalently
the size of the matrix minus the maximum modular nullity.
-/

noncomputable section
namespace Critical
open Module Submodule Finset

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {m n p : ℕ}

/-- Submodule of all multiples of an integer. -/
abbrev multiples (A : Type) [AddCommGroup A] (m : ℕ) :=
  LinearMap.range (LinearMap.lsmul ℤ A m)

theorem map_multiples (e : A ≃ₗ[ℤ] B) (m : ℕ) :
    (multiples A m).map e.toLinearMap = multiples B m := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨e x,(e.map_smul (m : ℤ) x).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨_,⟨x,rfl⟩,e.map_smul (m : ℤ) x⟩

def modEquiv (e : A ≃ₗ[ℤ] B) (m : ℕ) : ModN A m ≃ₗ[ℤ] ModN B m :=
  Submodule.Quotient.equiv _ _ e (map_multiples e m)

def multiplesEquiv (e : A ≃ₗ[ℤ] B) (m : ℕ) : multiples A m ≃ₗ[ℤ] multiples B m :=
  e.ofSubmodules _ _ (map_multiples e m)

def modProd (A B : Type) [AddCommGroup A] [AddCommGroup B] (m : ℕ) :
    ModN (A × B) m ≃ₗ[ℤ] ModN A m × ModN B m := by
  let f := (reduction A m).prodMap (reduction B m)
  have h : LinearMap.ker f = multiples (A × B) m := by
    ext x
    change (reduction A m x.1, reduction B m x.2) = 0 ↔ _
    rw [Prod.mk_eq_zero, reduction_eq_zero, reduction_eq_zero]
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨(a,b),Prod.ext ha hb⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := reduction_surjective _ _ x
    obtain ⟨y,rfl⟩ := reduction_surjective _ _ y
    exact ⟨(x,y),rfl⟩
  exact (Submodule.quotEquivOfEq _ _ h.symm).trans (f.quotKerEquivOfSurjective hs)

theorem multiples_pi {ι : Type} (A : ι → Type) [∀ i, AddCommGroup (A i)] (m : ℕ) :
    multiples (∀ i, A i) m = Submodule.pi Set.univ (fun i => multiples (A i) m) := by
  ext x
  rw [Submodule.mem_pi]
  constructor
  · rintro ⟨y,rfl⟩ i _
    exact ⟨y i,rfl⟩
  · intro h
    choose y hy using fun i => (show ∃ z : A i, (m : ℤ) • z = x i from h i (Set.mem_univ i))
    exact ⟨y,funext hy⟩

def modPi {ι : Type} [Fintype ι] (A : ι → Type) [∀ i, AddCommGroup (A i)] (m : ℕ) :
    ModN (∀ i, A i) m ≃ₗ[ℤ] (∀ i, ModN (A i) m) := by
  classical
  exact (Submodule.quotEquivOfEq _ _ (multiples_pi A m)).trans (Submodule.quotientPi _)

/-- Quotient of a cyclic group of order `n` by its multiples of `m`,
including the infinite cyclic group `n=0`. -/
theorem mod_zmod (m n : ℕ) :
    Nonempty (ModN (ZMod n) m ≃ₗ[ℤ] ZMod (Nat.gcd m n)) := by
  let g := Nat.gcd m n
  let q := ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod g)
  let f := q.toAddMonoidHom.toIntLinearMap
  have hq : ∀ x : ℤ, f (x : ZMod n) = (x : ZMod g) := fun x => map_intCast q x
  have hker : LinearMap.ker f = multiples (ZMod n) m := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
      rw [hq,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      obtain ⟨k,hk⟩ := h
      have he : x = (m : ℤ) * (Nat.gcdA m n * k) + n * (Nat.gcdB m n * k) := by
        rw [hk,show (g : ℤ) = _ from Nat.gcd_eq_gcd_ab m n,add_mul,mul_assoc,mul_assoc]
      refine ⟨((Nat.gcdA m n * k : ℤ) : ZMod n),?_⟩
      rw [LinearMap.lsmul_apply, ← Int.cast_smul_eq_zsmul (ZMod n), smul_eq_mul,
        ← Int.cast_mul, he, Int.cast_add, Int.cast_mul (n : ℤ), Int.cast_natCast,
        ZMod.natCast_self,zero_mul,add_zero]
    · rintro ⟨y,rfl⟩
      rw [LinearMap.lsmul_apply,map_smul,← Int.cast_smul_eq_zsmul (ZMod g),
        Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_left m n),zero_smul]
  have hf : Function.Surjective f := ZMod.castHom_surjective (Nat.gcd_dvd_right m n)
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)⟩

theorem mod_finite (A : Type) [AddCommGroup A] [Module.Finite ℤ A] (hm : 0 < m) :
    Finite (ModN A m) := by
  apply Module.finite_of_fg_torsion
  intro x
  obtain ⟨x,rfl⟩ := reduction_surjective A m x
  refine ⟨⟨(m : ℤ),mem_nonZeroDivisors_of_ne_zero (Int.ofNat_ne_zero.mpr hm.ne')⟩,?_⟩
  change (m : ℤ) • reduction A m x = 0
  rw [← map_smul,reduction_kill]

/-- The dimension of `A/pA` over the prime field. -/
def modDim (A : Type) [AddCommGroup A] (p : ℕ) : ℕ :=
  finrank (ZMod p) (ModN A p)

theorem mod_card (A : Type) [AddCommGroup A] [Module.Finite ℤ A] (hp : p.Prime) :
    Nat.card (ModN A p) = p ^ modDim A p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := mod_finite A hp.pos
  letI : Module.Finite (ZMod p) (ModN A p) := Module.Finite.of_finite
  rw [Nat.card_congr (finBasis (ZMod p) (ModN A p)).equivFun.toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod,prod_const,Finset.card_fin,modDim]

theorem modDim_equiv (e : A ≃ₗ[ℤ] B) (p : ℕ) : modDim A p = modDim B p :=
  (LinearEquiv.ofBijective ((modEquiv e p).toLinearMap.toAddMonoidHom.toZModLinearMap p)
    (modEquiv e p).bijective).finrank_eq

theorem modDim_prod [Module.Finite ℤ A] [Module.Finite ℤ B] (hp : p.Prime) :
    modDim (A × B) p = modDim A p + modDim B p := by
  apply (Nat.pow_right_inj hp.one_lt).mp
  rw [← mod_card _ hp, Nat.card_congr (modProd A B p).toEquiv, Nat.card_prod,
    mod_card _ hp, mod_card _ hp,pow_add]

theorem modDim_pi {ι : Type} [Fintype ι] (A : ι → Type) [∀ i, AddCommGroup (A i)]
    [∀ i, Module.Finite ℤ (A i)] (hp : p.Prime) :
    modDim (∀ i, A i) p = ∑ i, modDim (A i) p := by
  apply (Nat.pow_right_inj hp.one_lt).mp
  rw [← mod_card _ hp, Nat.card_congr (modPi A p).toEquiv, Nat.card_pi]
  simp_rw [mod_card _ hp, Finset.prod_pow_eq_pow_sum]

theorem modDim_free [Module.Free ℤ A] [Module.Finite ℤ A] (hp : p.Prime) :
    modDim A p = finrank ℤ A := by
  letI : Fact p.Prime := ⟨hp⟩
  exact finrank_modN _ _

theorem modDim_int (hp : p.Prime) : modDim ℤ p = 1 := (modDim_free hp).trans (finrank_self _)

theorem zmod_fg (n : ℕ) : Module.Finite ℤ (ZMod n) :=
  Module.Finite.of_surjective (Int.castAddHom (ZMod n)).toIntLinearMap ZMod.intCast_surjective

attribute [local instance] zmod_fg

theorem modDim_zmod (hp : p.Prime) (n : ℕ) : modDim (ZMod n) p = if p ∣ n then 1 else 0 := by
  apply (Nat.pow_right_inj hp.one_lt).mp
  rw [← mod_card _ hp, Nat.card_congr (mod_zmod p n).some.toEquiv, Nat.card_zmod]
  split
  · rename_i h
    rw [pow_one,Nat.gcd_eq_left_iff_dvd.mpr h]
  · rename_i h
    rw [pow_zero]
    exact (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one

/-- Number of Smith entries equal to one. -/
def unitCount (s : Fin n → ℕ) : ℕ := (univ.filter fun i => s i = 1).card

/-- Number of diagonal entries divisible by `m` (a zero entry counts). -/
def divisibleCount (s : Fin n → ℕ) (m : ℕ) : ℕ := (univ.filter fun i => m ∣ s i).card

theorem unitCount_le (s : Fin n → ℕ) : unitCount s ≤ n :=
  (card_filter_le _ _).trans (Finset.card_fin _).le

theorem unitCount_add (s : Fin n → ℕ) :
    unitCount s + (univ.filter fun i => s i ≠ 1).card = n :=
  (Finset.filter_card_add_filter_neg_card_eq_card (fun i => s i = 1)).trans (Finset.card_fin _)

theorem unitCount_zero_iff {s : Fin n → ℕ} : unitCount s = 0 ↔ ∀ i, s i ≠ 1 := by
  simp [unitCount,Finset.card_eq_zero,Finset.filter_eq_empty_iff]

theorem DivChain.unitCount_zero {s : Fin n → ℕ} (h : DivChain s) (hn : 0 < n) :
    unitCount s = 0 ↔ s ⟨0,hn⟩ ≠ 1 := by
  rw [unitCount_zero_iff]
  refine ⟨fun hs => hs _,fun hs i hi => hs ?_⟩
  exact Nat.dvd_one.mp (hi ▸ h ⟨0,hn⟩ i (Nat.zero_le _))

theorem divisibleCount_le (s : Fin n → ℕ) (hp : p.Prime) :
    divisibleCount s p ≤ n - unitCount s := by
  have h := unitCount_add s
  have hs : (univ.filter fun i => p ∣ s i) ⊆ (univ.filter fun i => s i ≠ 1) := by
    intro i hi
    obtain ⟨hi,hp'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,fun he => hp.not_dvd_one (he ▸ hp')⟩
  have := card_le_card hs
  unfold divisibleCount
  omega

theorem DivChain.max_count {s : Fin n → ℕ} (h : DivChain s) :
    ∃ p : ℕ, p.Prime ∧ divisibleCount s p = n - unitCount s := by
  let I := univ.filter fun i => s i ≠ 1
  have he : I.card = n - unitCount s := by
    have h' := unitCount_add s
    unfold I
    omega
  by_cases hi : I.Nonempty
  · let i := I.min' hi
    have him : i ∈ I := I.min'_mem hi
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (mem_filter.mp him).2
    refine ⟨p,hp,le_antisymm (divisibleCount_le s hp) ?_⟩
    rw [← he]
    apply Finset.card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,dvd_trans hp' (h i j (I.min'_le _ hj))⟩
  · refine ⟨2,Nat.prime_two,le_antisymm (divisibleCount_le s Nat.prime_two) ?_⟩
    rw [← he, Finset.not_nonempty_iff_eq_empty.mp hi, card_empty]
    exact Nat.zero_le _

namespace Smith

variable {s : Fin n → ℕ} {T : Module.End ℤ A}

theorem nullity (h : Smith T s) (hp : p.Prime) :
    modDim (Coker T) p = divisibleCount s p := by
  rw [modDim_equiv h.cokernel.some p, modDim_pi _ hp]
  simp_rw [modDim_zmod hp, ← Finset.card_filter]
  rfl

theorem units (h : Smith T s) :
    IsGreatest {k : ℕ | ∃ p : ℕ, p.Prime ∧ modDim (Coker T) p = k} (n - unitCount s) := by
  constructor
  · obtain ⟨p,hp,he⟩ := h.chain.max_count
    exact ⟨p,hp,(h.nullity hp).trans he⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [h.nullity hp]
    exact divisibleCount_le _ hp

theorem unit_count (h : Smith T s) :
    unitCount s = n - sSup {k : ℕ | ∃ p : ℕ, p.Prime ∧ modDim (Coker T) p = k} := by
  rw [h.units.csSup_eq, Nat.sub_sub_self (unitCount_le s)]

end Smith
end Critical
