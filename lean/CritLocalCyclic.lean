import CritLocalAdapt

/-!
# Genuine decompositions by monic polynomials over a PID

A decomposition is a linear equivalence from the direct sum of the
polynomial quotients that intertwines multiplication by X with the given
operator. We relate this to generators, relations and a rank count.
-/

namespace Critical.Local
open Module Polynomial Finset
noncomputable section

variable {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {b : ℕ} {P : Fin b → R[X]} {T : Module.End R M} {v : Fin b → M}

abbrev Strings (P : Fin b → R[X]) := ∀ i, AdjoinRoot (P i)

def Decomposes (T : Module.End R M) (P : Fin b → R[X]) : Prop :=
  (∀ i, (P i).Monic) ∧ ∃ e : Strings P ≃ₗ[R] M, ∀ x,
    T (e x) = e (fun i => AdjoinRoot.root (P i) * x i)

structure Presentation (T : Module.End R M) (P : Fin b → R[X]) (v : Fin b → M) : Prop where
  monic : ∀ i, (P i).Monic
  size : ∑ i, (P i).natDegree = finrank R M
  kill : ∀ i, aeval T (P i) (v i) = 0
  spanning : ∀ y, ∃ f : Fin b → R[X], (∑ i, aeval T (f i) (v i)) = y

omit [IsPrincipalIdealRing R] in
theorem strings_rank (hp : ∀ i, (P i).Monic) :
    finrank R (Strings P) = ∑ i, (P i).natDegree := by
  letI : ∀ i, Module.Free R (AdjoinRoot (P i)) := fun i => (hp i).free_adjoinRoot
  letI : ∀ i, Module.Finite R (AdjoinRoot (P i)) := fun i => (hp i).finite_adjoinRoot
  rw [finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  rw [finrank_eq_card_basis (AdjoinRoot.powerBasisAux' (hp i)), Fintype.card_fin]

omit [IsPrincipalIdealRing R] [IsDomain R] in
theorem action (e : Strings P ≃ₗ[R] M) (he : ∀ x, T (e x) =
    e (fun i => AdjoinRoot.root (P i) * x i)) (f : R[X]) (x : Strings P) :
    aeval T f (e x) = e (fun i => AdjoinRoot.mk (P i) f * x i) := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,Module.algebraMap_end_apply,← e.map_smul]
    apply congrArg e
    funext i
    rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
    rfl
  | add a d ha hd =>
    rw [_root_.map_add,LinearMap.add_apply,ha,hd,← e.map_add]
    apply congrArg e
    funext i
    rw [Pi.add_apply, _root_.map_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ',mul_left_comm,_root_.map_mul,Module.End.mul_apply,ih,aeval_X,he]
    apply congrArg e
    funext i
    rw [_root_.map_mul _ X,AdjoinRoot.mk_X,mul_assoc]

omit [IsPrincipalIdealRing R] in
theorem Decomposes.generators (H : Decomposes T P) : ∃ v, Presentation T P v := by
  obtain ⟨hp,e,he⟩ := H
  let v := fun i => e (Pi.single i 1)
  refine ⟨v,hp,(strings_rank hp).symm.trans e.finrank_eq,?_,?_⟩
  · intro i
    unfold v
    rw [action e he, ← e.map_zero]
    apply congrArg e
    funext j
    by_cases h : i = j
    · subst j
      simp [AdjoinRoot.mk_self]
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    choose f hf using fun i => AdjoinRoot.mk_surjective (x i)
    refine ⟨f, ?_⟩
    unfold v
    simp_rw [action e he]
    rw [← map_sum]
    apply congrArg e
    funext j
    rw [Finset.sum_apply, sum_eq_single_of_mem j (mem_univ _)]
    · simp [hf]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]

def stringMap (T : Module.End R M) (Q : R[X]) (x : M) (hx : aeval T Q x = 0) :
    AdjoinRoot Q →ₗ[R] M :=
  ((Ideal.span {Q} : Ideal R[X]).restrictScalars R).liftQ
    ((LinearMap.applyₗ x).comp (aeval T).toLinearMap) (by
      intro f hf
      obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp (show f ∈ (Ideal.span {Q} : Ideal R[X]) from hf)
      change aeval T (Q * g) x = 0
      rw [mul_comm, _root_.map_mul, Module.End.mul_apply, hx, map_zero])

namespace Presentation

def realize (H : Presentation T P v) : Strings P →ₗ[R] M :=
  ∑ i, (stringMap T (P i) (v i) (H.kill i)).comp (LinearMap.proj i)

omit [IsPrincipalIdealRing R] [IsDomain R] in
theorem realize_mk (H : Presentation T P v) (f : Fin b → R[X]) :
    H.realize (fun i => AdjoinRoot.mk (P i) (f i)) = ∑ i, aeval T (f i) (v i) := by
  rw [realize,LinearMap.sum_apply]
  rfl

theorem bijective (H : Presentation T P v) : Function.Bijective H.realize := by
  letI : ∀ i, Module.Free R (AdjoinRoot (P i)) := fun i => (H.monic i).free_adjoinRoot
  letI : ∀ i, Module.Finite R (AdjoinRoot (P i)) := fun i => (H.monic i).finite_adjoinRoot
  have sur : Function.Surjective H.realize := by
    intro y
    obtain ⟨f,hf⟩ := H.spanning y
    exact ⟨_,(H.realize_mk f).trans hf⟩
  have he := congrArg Cardinal.toNat H.realize.rank_range_add_rank_ker
  rw [Cardinal.toNat_add (rank_lt_aleph0 _ _) (rank_lt_aleph0 _ _)] at he
  change finrank R (LinearMap.range H.realize) + finrank R (LinearMap.ker H.realize) =
    finrank R (Strings P) at he
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, strings_rank H.monic, H.size] at he
  refine ⟨LinearMap.ker_eq_bot.mp ?_,sur⟩
  by_contra h
  have hh := Submodule.one_le_finrank_iff.mpr h
  omega

theorem relation (H : Presentation T P v) (f : Fin b → R[X])
    (h : (∑ i, aeval T (f i) (v i)) = 0) (i : Fin b) : P i ∣ f i := by
  rw [← H.realize_mk, ← H.realize.map_zero] at h
  exact AdjoinRoot.mk_eq_zero.mp (congrFun (H.bijective.1 h) i)

theorem decomposes (H : Presentation T P v) : Decomposes T P := by
  refine ⟨H.monic, LinearEquiv.ofBijective _ H.bijective, ?_⟩
  intro x
  choose f hf using fun i => AdjoinRoot.mk_surjective (x i)
  change T (H.realize x) = H.realize (fun i => AdjoinRoot.root (P i) * x i)
  rw [← funext hf, H.realize_mk, map_sum]
  simp_rw [← AdjoinRoot.mk_X, ← _root_.map_mul]
  rw [H.realize_mk]
  simp only [_root_.map_mul,aeval_X,Module.End.mul_apply]

end Presentation

end
end Critical.Local
