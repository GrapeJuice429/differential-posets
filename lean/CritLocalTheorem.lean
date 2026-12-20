import CritLocalLift
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The local lifting lemma

The indexing lists the largest polynomial first, so a prefix of length
equal to the rank gap receives an extra X. If there are fewer polynomials
than this, padding by ones gives exactly the new copies of X.
-/

namespace Critical.Local
open Module Polynomial Finset
noncomputable section

variable {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {b : ℕ} {P : Fin b → R[X]} {T : Module.End R M} {v : Fin b → M}
  {U : M →ₗ[R] N} {D : N →ₗ[R] M}

/-- Add trailing unit polynomials and extend exactly the first `g` strings. -/
def extra (g : ℕ) (P : Fin b → R[X]) (i : Fin b) : R[X] :=
  if i ∈ prefixSet b g then P i * X else P i

def pad (k : ℕ) (P : Fin b → R[X]) : Fin (b+k) → R[X] :=
  Fin.append P (fun _ => 1)

def lifted (g : ℕ) (P : Fin b → R[X]) : Fin (b+(g-b)) → R[X] :=
  extra g (pad (g-b) P)

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem lifted_old (g : ℕ) (P : Fin b → R[X]) (i : Fin b) :
    lifted g P (i.castAdd (g-b)) = if i.val < g then P i * X else P i := by
  simp only [lifted,extra,pad,mem_prefixSet,Fin.append_left]
  rfl

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem lifted_new (g : ℕ) (P : Fin b → R[X]) (i : Fin (g-b)) :
    lifted g P (i.natAdd b) = X := by
  have h : (i.natAdd b).val < g := by change b + i.val < g; omega
  simp only [lifted,extra,pad,mem_prefixSet,if_pos h,Fin.append_right,one_mul]

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem pad_chain (k : ℕ) (h : ∀ i j, i ≤ j → P j ∣ P i) :
    ∀ i j, i ≤ j → pad k P j ∣ pad k P i := by
  intro i j hij
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j => simpa only [pad,Fin.append_left] using h i j hij
    | right j => simp [pad]
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      change b + i.val ≤ j.val at hij
      omega
    | right j => simp [pad]

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem Presentation.pad (H : Presentation T P v) (k : ℕ) :
    Presentation T (Local.pad k P) (Fin.append v (fun _ => 0)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [Local.pad,H.monic]
  · rw [Fin.sum_univ_add]
    simp [Local.pad,H.size]
  · intro i
    cases i using Fin.addCases <;> simp [Local.pad,H.kill]
  · intro y
    obtain ⟨f,hf⟩ := H.spanning y
    refine ⟨Fin.append f (fun _ => 0), ?_⟩
    rw [Fin.sum_univ_add]
    simp [hf]

omit [IsPrincipalIdealRing R] in
theorem extra_size {g : ℕ} (hb : g ≤ b) (hp : ∀ i, (P i).Monic) :
    (∑ i, (extra g P i).natDegree) = (∑ i, (P i).natDegree) + g := by
  have h (i) : (extra g P i).natDegree = (P i).natDegree +
      if i ∈ prefixSet b g then 1 else 0 := by
    by_cases hi : i ∈ prefixSet b g
    · rw [extra,if_pos hi,if_pos hi,natDegree_mul_X (hp i).ne_zero]
    · rw [extra,if_neg hi,if_neg hi,add_zero]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_univ_mem,Nat.cast_id,card_prefixSet hb]

theorem Presentation.extend [IsLocalRing R] [Module.Free R N] [Module.Finite R N]
    (H : Presentation (D.comp U) P v) (hc : ∀ i j, i ≤ j → P j ∣ P i)
    (hu : ∃ L : N →ₗ[R] M, L.comp U = LinearMap.id) (hd : Function.Surjective D)
    (hb : finrank R (Complement U) ≤ b) :
    Decomposes (U.comp D) (extra (finrank R (Complement U)) P) := by
  obtain ⟨w,hw,hs⟩ := adjusted H hc hu hd hb
  let S := prefixSet b (finrank R (Complement U))
  have h₁ (f : R[X]) (i : Fin b) : aeval (U.comp D) (f * X) (w i) =
      U (aeval (D.comp U) f (v i)) := by
    rw [_root_.map_mul,Module.End.mul_apply,aeval_X,LinearMap.comp_apply,hw,intertwine]
  apply Presentation.decomposes (v := fun i => if i ∈ S then w i else U (v i))
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold extra
    split
    · exact (H.monic i).mul monic_X
    · exact H.monic i
  · rw [extra_size hb H.monic,H.size,complementary_rank hu]
  · intro i
    by_cases hi : i ∈ S
    · rw [extra,if_pos hi,if_pos hi,h₁,H.kill,map_zero]
    · rw [extra,if_neg hi,if_neg hi,intertwine,H.kill,map_zero]
  · intro y
    obtain ⟨a,x,hy⟩ := hs y
    obtain ⟨f,hx⟩ := H.spanning x
    let g := fun i => if i ∈ S then C (a i) + f i * X else f i
    have hterm (i) : aeval (U.comp D) (g i) (if i ∈ S then w i else U (v i)) =
        (if i ∈ S then a i • w i else 0) + U (aeval (D.comp U) (f i) (v i)) := by
      by_cases hi : i ∈ S
      · simp only [g,if_pos hi,_root_.map_add,LinearMap.add_apply,apply_const,h₁]
      · simp only [g,if_neg hi,intertwine,zero_add]
    refine ⟨g,?_⟩
    simp_rw [hterm]
    rw [sum_add_distrib, ← _root_.map_sum, ← sum_filter, filter_univ_mem,hx]
    exact hy

/-- The local lifting lemma over any local PID. No assumption of
injectivity of the composite is needed. -/
theorem lift [IsLocalRing R] [Module.Free R N] [Module.Finite R N]
    (H : Decomposes (D.comp U) P) (hc : ∀ i j, i ≤ j → P j ∣ P i)
    (hu : ∃ L : N →ₗ[R] M, L.comp U = LinearMap.id) (hd : Function.Surjective D) :
    Decomposes (U.comp D) (lifted (finrank R N - finrank R M) P) := by
  obtain ⟨x,hx⟩ := H.generators
  have h := complementary_rank hu
  rw [show finrank R N - finrank R M = finrank R (Complement U) by omega]
  exact (hx.pad _).extend (pad_chain _ hc) hu hd (by omega)

section Integers

variable (p : Ideal ℤ) [p.IsPrime]

theorem localization_pid : IsPrincipalIdealRing (Localization.AtPrime p) := by
  constructor
  intro J
  rw [← IsLocalization.map_comap p.primeCompl (Localization.AtPrime p) J]
  let I := J.comap (algebraMap ℤ (Localization.AtPrime p))
  have h : I = Ideal.span {Submodule.IsPrincipal.generator I} :=
    (Submodule.IsPrincipal.span_singleton_generator I).symm
  change Submodule.IsPrincipal (I.map _)
  rw [h, Ideal.map_span,Set.image_singleton]
  infer_instance

local notation "Rₚ" => Localization.AtPrime p

/-- The statement for the ring of integers localized at a prime ideal. -/
theorem lift_at_prime {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module Rₚ A] [Module Rₚ B] [Module.Free Rₚ B] [Module.Finite Rₚ B]
    {U : A →ₗ[Rₚ] B} {D : B →ₗ[Rₚ] A} {k : ℕ} {P : Fin k → Rₚ[X]}
    (H : Decomposes (D.comp U) P) (hc : ∀ i j, i ≤ j → P j ∣ P i)
    (hu : ∃ L : B →ₗ[Rₚ] A, L.comp U = LinearMap.id) (hd : Function.Surjective D) :
    Decomposes (U.comp D) (lifted (finrank Rₚ B - finrank Rₚ A) P) := by
  letI := localization_pid p
  exact lift H hc hu hd

end Integers

end
end Critical.Local
