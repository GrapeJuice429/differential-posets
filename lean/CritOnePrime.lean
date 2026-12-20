import CritLocalTheorem
import CritSystem

/-!
# Why the prime in the gap comparison matters

The comparison following Lemma 2 chooses a prime divisor of rj.
Splitting at just one unrelated prime is insufficient. Over ℤ localized
at 3 take r = 2 and ranks 1, 1, 2, 4, .... Every up map splits, every
down map is onto and every DU is injective, yet g₁ = 0 < g₀ = 1.
-/

namespace Critical.OnePrime
open Module
noncomputable section

def Index : ℕ → Type := Nat.rec Unit (fun _ I => I ⊕ I)

instance finiteIndex (n : ℕ) : Fintype (Index n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Index n ⊕ Index n))

variable (R : Type) [CommRing R]

abbrev V (n : ℕ) := Index (n-1) → R

def pair (n : ℕ) : V R (n+2) ≃ₗ[R] V R (n+1) × V R (n+1) :=
  LinearEquiv.sumArrowLequivProdArrow (Index n) (Index n) R R

def U : ∀ n, V R n →ₗ[R] V R (n+1)
  | 0 => LinearMap.id
  | n+1 => (pair R n).symm.toLinearMap.comp (LinearMap.inl _ _ _)

def D : ∀ n, V R (n+1) →ₗ[R] V R n
  | 0 => (2 : R) • LinearMap.id
  | n+1 => ((((U R n).comp (D n) + (2:R) • LinearMap.id).comp
      (LinearMap.fst _ _ _)) + LinearMap.snd _ _ _).comp (pair R n).toLinearMap

theorem split (n : ℕ) : ∃ L : V R (n+1) →ₗ[R] V R n, L.comp (U R n) = LinearMap.id := by
  cases n with
  | zero => exact ⟨LinearMap.id,rfl⟩
  | succ n =>
    refine ⟨(LinearMap.fst _ _ _).comp (pair R n).toLinearMap,?_⟩
    apply LinearMap.ext
    intro x
    change ((pair R n) ((pair R n).symm (x,0))).1 = x
    rw [LinearEquiv.apply_symm_apply]

theorem onto (unit : IsUnit (2:R)) (n : ℕ) : Function.Surjective (D R n) := by
  cases n with
  | zero => exact (unit.smul_bijective (β := V R 0)).surjective
  | succ n =>
    intro x
    refine ⟨(pair R n).symm (0,x),?_⟩
    simp [D]

theorem step (n : ℕ) :
    (D R (n+1)).comp (U R (n+1)) = (U R n).comp (D R n) + (2:R) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,D,U,LinearEquiv.coe_coe,LinearMap.inl_apply,
    LinearEquiv.apply_symm_apply,LinearMap.add_apply,LinearMap.fst_apply,
    LinearMap.snd_apply,add_zero]

variable [IsDomain R] [CharZero R]

theorem shifted (n k : ℕ) (x : V R n)
    (h : D R n (U R n x) + (k:R) • x = 0) : x = 0 := by
  induction n generalizing k with
  | zero =>
    change (2 : R) • x + (k:R) • x = 0 at h
    rw [← add_smul] at h
    have ne : (2:R) + k ≠ 0 := by exact_mod_cast (by omega : 2 + k ≠ 0)
    exact (smul_eq_zero.mp h).resolve_left ne
  | succ n ih =>
    have law := LinearMap.congr_fun (step R n) x
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply] at law
    rw [law,add_assoc,← add_smul] at h
    have lower := congrArg (D R n) h
    rw [map_add,map_smul,map_zero] at lower
    have hx := ih (2+k) (D R n x) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using lower)
    rw [hx,map_zero,zero_add] at h
    have ne : (2:R) + k ≠ 0 := by exact_mod_cast (by omega : 2 + k ≠ 0)
    exact (smul_eq_zero.mp h).resolve_left ne

/-- Failure of the comparison g₁ ≥ g₀ with rj = 2, while all the
individual lifting hypotheses hold. -/
def Fails (R : Type) [CommRing R] : Prop :=
  let p (n : ℕ) := finrank R (V R n)
  p 0 = 1 ∧ p 1 = 1 ∧ gap p 1 < gap p 0 ∧
  (∀ n, Module.Free R (V R n) ∧ Module.Finite R (V R n)) ∧
  (∀ n, ∃ L : V R (n+1) →ₗ[R] V R n, L.comp (U R n) = LinearMap.id) ∧
  (∀ n, Function.Surjective (D R n)) ∧
  (∀ n, Function.Injective ((D R n).comp (U R n))) ∧
  (D R 0).comp (U R 0) = (2 : R) • LinearMap.id ∧
  ∀ n, (D R (n+1)).comp (U R (n+1)) = (U R n).comp (D R n) + (2:R) • LinearMap.id

theorem failure (unit : IsUnit (2:R)) : Fails R := by
  have size : finrank R (V R 0) = 1 := by
    change finrank R (Unit → R) = 1
    rw [finrank_pi,Fintype.card_unit]
  have size' : finrank R (V R 1) = 1 := size
  refine ⟨size,size',?_,fun _ => ⟨inferInstance,inferInstance⟩,split R,onto R unit,?_,rfl,step R⟩
  · change finrank R (V R 1) - finrank R (V R 0) < finrank R (V R 0)
    rw [size']
    decide
  · intro n
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact shifted R n 0 x (by simpa using hx)

def three : Ideal ℤ := Ideal.span {(3:ℤ)}

instance primeThree : three.IsPrime :=
  (Ideal.span_singleton_prime (by decide : (3:ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3))

theorem at_three : Fails (Localization.AtPrime three) := by
  let R := Localization.AtPrime three
  have hx : (2:ℤ) ∈ three.primeCompl := by
    rw [Ideal.mem_primeCompl_iff,three,Ideal.mem_span_singleton]
    decide
  have h : IsUnit (algebraMap ℤ R 2) := IsLocalization.map_units R (M := three.primeCompl) ⟨2,hx⟩
  letI : CharZero R := by
    constructor
    intro m n eq
    apply Nat.cast_injective (R := ℤ)
    apply IsLocalization.injective R three.primeCompl_le_nonZeroDivisors
    simpa only [map_natCast] using eq
  apply failure
  simpa using h

end
end Critical.OnePrime
