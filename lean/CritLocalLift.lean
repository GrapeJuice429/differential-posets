import CritLocalCyclic
import Mathlib.Tactic.Abel

/-!
# Local cyclic lifting

The smaller module is presented by monic cyclic relations in reverse
divisibility order. We construct the presentation of its quotient by
the down-up map and obtain compatible lifts in the larger module.
-/

namespace Critical.Local
open Module Polynomial Finset
noncomputable section

variable {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {b : ℕ} {P : Fin b → R[X]} {T : Module.End R M} {v : Fin b → M}
  {U : M →ₗ[R] N} {D : N →ₗ[R] M}

abbrev Complement (U : M →ₗ[R] N) := N ⧸ LinearMap.range U
abbrev project (U : M →ₗ[R] N) : N →ₗ[R] Complement U := (LinearMap.range U).mkQ
abbrev residueKernel (U : M →ₗ[R] N) (D : N →ₗ[R] M) : Submodule R (Complement U) :=
  (LinearMap.ker D).map (project U)

section Basic
omit [IsDomain R] [IsPrincipalIdealRing R]

theorem project_up (U : M →ₗ[R] N) (x : M) : project U (U x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

theorem apply_const (T : Module.End R M) (c : R) (x : M) :
    aeval T (C c) x = c • x := by rw [aeval_C, Module.algebraMap_end_apply]

theorem apply_split (T : Module.End R M) (f : R[X]) (x : M) :
    aeval T f x = T (aeval T f.divX x) + f.eval 0 • x := by
  calc
    _ = aeval T (X * f.divX + C (f.coeff 0)) x := by rw [X_mul_divX_add]
    _ = _ := by
      rw [_root_.map_add, LinearMap.add_apply, apply_const, _root_.map_mul, aeval_X,
        Module.End.mul_apply, coeff_zero_eq_eval_zero]

theorem intertwine (U : M →ₗ[R] N) (D : N →ₗ[R] M) (f : R[X]) (x : M) :
    aeval (U.comp D) f (U x) = U (aeval (D.comp U) f x) := by
  induction f using Polynomial.induction_on with
  | C a => rw [apply_const,apply_const,map_smul]
  | add a c ha hc =>
    rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, LinearMap.add_apply,
      _root_.map_add, ha, hc]
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm, _root_.map_mul (aeval _), _root_.map_mul (aeval (D.comp U)),
      aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

end Basic

theorem split_free [Module.Free R N] [Module.Finite R N]
    (h : ∃ L : N →ₗ[R] M, L.comp U = LinearMap.id) :
    Module.Free R (Complement U) := by
  obtain ⟨L,hL⟩ := h
  let π : N →ₗ[R] N := LinearMap.id - U.comp L
  have hπ : LinearMap.ker π = LinearMap.range U := by
    ext y
    change y - U (L y) = 0 ↔ ∃ x, U x = y
    constructor
    · exact fun h => ⟨L y,(sub_eq_zero.mp h).symm⟩
    · rintro ⟨x,rfl⟩
      rw [show L (U x) = x from LinearMap.congr_fun hL x, sub_self]
  exact Module.Free.of_equiv (π.quotKerEquivRange.symm.trans
    (Submodule.quotEquivOfEq _ _ hπ))

omit [IsPrincipalIdealRing R] in
theorem complementary_rank [Module.Finite R N] (h : ∃ L : N →ₗ[R] M, L.comp U = LinearMap.id) :
    finrank R M + finrank R (Complement U) = finrank R N := by
  obtain ⟨L,hL⟩ := h
  have hu : Function.Injective U :=
    Function.LeftInverse.injective (g := L) (fun x => LinearMap.congr_fun hL x)
  rw [add_comm]
  simpa only [LinearMap.finrank_range_of_inj hu] using
    (LinearMap.range U).finrank_quotient_add_finrank

theorem Presentation.detect (H : Presentation T P v) (a : Fin b → R) (x : M)
    (ha : (∑ i, a i • v i) = T x) (i : Fin b) : (P i).eval 0 ∣ a i := by
  obtain ⟨f,hf⟩ := H.spanning x
  let A := fun j => C (a j) - X * f j
  have hA : (∑ j, aeval T (A j) (v j)) = 0 := by
    simp only [A, _root_.map_sub, LinearMap.sub_apply, _root_.map_mul, Module.End.mul_apply,
      apply_const, aeval_X, sum_sub_distrib]
    rw [← _root_.map_sum, hf, ha, sub_self]
  simpa only [A,eval_sub,eval_C,eval_mul,eval_X,zero_mul,sub_zero] using
    (eval_dvd (x := (0:R)) (H.relation A hA i))

theorem Presentation.relations (H : Presentation (D.comp U) P v)
    (hc : ∀ i j, i ≤ j → P j ∣ P i) {w : Fin b → N} (hw : ∀ i, D (w i) = v i) :
    Relations (residueKernel U D) (fun i => (P i).eval 0) (fun i => project U (w i)) := by
  refine ⟨fun i j hij => eval_dvd (hc i j hij), ?_, ?_, ?_⟩
  · intro i
    let x := aeval (D.comp U) (P i).divX (v i)
    refine ⟨U x + (P i).eval 0 • w i, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [_root_.map_add, map_smul, hw]
      have h := H.kill i
      rw [apply_split] at h
      exact h
    · rw [_root_.map_add, project_up, zero_add, map_smul]
  · intro y
    obtain ⟨y,rfl⟩ := (LinearMap.range U).mkQ_surjective y
    obtain ⟨f,h⟩ := H.spanning (D y)
    let x := ∑ i, aeval (D.comp U) (f i).divX (v i)
    let a := fun i => (f i).eval 0
    have he : D (U x) + (∑ i, a i • v i) = D y := by
      simp_rw [apply_split (D.comp U) (f _) (v _)] at h
      rw [Finset.sum_add_distrib, ← _root_.map_sum] at h
      exact h
    refine ⟨a, y - (∑ i, a i • w i) - U x, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [_root_.map_sub, _root_.map_sub, _root_.map_sum, ← he]
      simp_rw [map_smul, hw]
      abel
    · rw [_root_.map_sub, project_up, sub_zero, _root_.map_sub, _root_.map_sum]
      simp_rw [map_smul]
  · intro a h i
    obtain ⟨k,hk,hq⟩ := h
    have hzero : project U ((∑ j, a j • w j) - k) = 0 := by
      rw [_root_.map_sub, _root_.map_sum]
      simp_rw [map_smul]
      exact sub_eq_zero.mpr hq.symm
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hzero
    apply H.detect a x _ i
    rw [LinearMap.comp_apply,hx,_root_.map_sub,_root_.map_sum,LinearMap.mem_ker.mp hk,sub_zero]
    simp_rw [map_smul, hw]

theorem adjusted [IsLocalRing R] [Module.Free R N] [Module.Finite R N]
    (H : Presentation (D.comp U) P v) (hc : ∀ i j, i ≤ j → P j ∣ P i)
    (hu : ∃ L : N →ₗ[R] M, L.comp U = LinearMap.id) (hd : Function.Surjective D)
    (hb : finrank R (Complement U) ≤ b) :
    ∃ w : Fin b → N, (∀ i, D (w i) = v i) ∧
      ∀ y, ∃ (a : Fin b → R) (x : M),
        (∑ i ∈ prefixSet b (finrank R (Complement U)), a i • w i) + U x = y := by
  letI := split_free hu
  choose u hw using fun i => hd (v i)
  obtain ⟨t,ht,hs⟩ := (H.relations hc hw).adapt hb
  choose k hk he using fun i => Submodule.mem_map.mp (ht i)
  let w := fun i => k i + u i
  have hw' (i) : project U (w i) = t i := by
    rw [show w i = k i + u i from rfl, _root_.map_add, he, sub_add_cancel]
  refine ⟨w, ?_, ?_⟩
  · intro i
    simp only [w, _root_.map_add, LinearMap.mem_ker.mp (hk i), zero_add, hw]
  · intro y
    obtain ⟨a,hz⟩ := hs (project U y)
    have hq : project U (y - (∑ i ∈ prefixSet b (finrank R (Complement U)), a i • w i)) = 0 := by
      rw [_root_.map_sub, _root_.map_sum]
      simp_rw [map_smul, hw']
      exact sub_eq_zero.mpr hz.symm
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    exact ⟨a,x,by rw [hx,add_sub_cancel]⟩

end
end Critical.Local
