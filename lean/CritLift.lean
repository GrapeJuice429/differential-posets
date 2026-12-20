import CritAdapt
import Mathlib.Tactic.Abel

/-!
# Lifting polynomial strings along a split pair

The proof constructs the right-exact sequence on the quotient by the up map.
A family of generators spans modulo `m` with exact annihilators over `ℤ`.
The same lifting argument works for `m = 0` whenever the complementary
lattice admits an adapted integral basis.
-/

noncomputable section
namespace Critical
open Module Submodule LinearMap Polynomial Finset

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {m : ℤ} {b : ℕ} {P : Fin b → ℤ[X]} {v : Fin b → M}
  {T : Module.End ℤ M} {U : M →ₗ[ℤ] N} {D : N →ₗ[ℤ] M}

theorem apply_const (T : Module.End ℤ M) (c : ℤ) (x : M) :
    aeval T (C c) x = c • x := by rw [aeval_C, Module.algebraMap_end_apply]

theorem apply_split (T : Module.End ℤ M) (f : ℤ[X]) (x : M) :
    aeval T f x = T (aeval T f.divX x) + f.eval 0 • x := by
  calc
    _ = aeval T (X * f.divX + C (f.coeff 0)) x := by rw [X_mul_divX_add]
    _ = _ := by
      rw [map_add, LinearMap.add_apply, apply_const, map_mul, aeval_X,
        Module.End.mul_apply, coeff_zero_eq_eval_zero]

theorem aeval_intertwines {S : Module.End ℤ N} (U : M →ₗ[ℤ] N)
    (h : ∀ x, S (U x) = U (T x)) (f : ℤ[X]) (x : M) :
    aeval S f (U x) = U (aeval T f x) := by
  induction f using Polynomial.induction_on with
  | C a => rw [apply_const, apply_const, map_smul]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm, map_mul (aeval S), map_mul (aeval T), aeval_X, aeval_X,
      Module.End.mul_apply, Module.End.mul_apply, ih, h]

/-- Add a scalar to the operator, shifting every root by that scalar. -/
theorem CyclicAt.shift (H : CyclicAt m T P v) (c : ℤ) :
    CyclicAt m (T + c • LinearMap.id) (fun i => (P i).comp (X - C c)) v := by
  have heval : ∀ f : ℤ[X], aeval (T + c • LinearMap.id) (f.comp (X - C c)) = aeval T f := by
    intro f
    rw [aeval_comp, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Module.End.one_eq_id, add_sub_cancel_right]
  refine ⟨fun i => (H.monic i).comp (monic_X_sub_C c) (by rw [natDegree_X_sub_C]; decide), ?_, ?_, ?_⟩
  · simpa only [natDegree_comp, natDegree_X_sub_C, mul_one] using H.size
  · intro i
    rw [heval, H.kill]
  · intro y
    obtain ⟨f,z,h⟩ := H.span y
    exact ⟨fun i => (f i).comp (X - C c), z, by simp_rw [heval]; exact h⟩

/-- The complementary lattice. -/
abbrev Complement (U : M →ₗ[ℤ] N) := N ⧸ LinearMap.range U

/-- Projection modulo the up image. -/
abbrev project (U : M →ₗ[ℤ] N) : N →ₗ[ℤ] Complement U := (LinearMap.range U).mkQ

theorem project_up (U : M →ₗ[ℤ] N) (x : M) : project U (U x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

theorem split_free [Module.Free ℤ N] [Module.Finite ℤ N] (h : ∃ L : N →ₗ[ℤ] M, L.comp U = LinearMap.id) :
    Module.Free ℤ (Complement U) := by
  obtain ⟨L,hL⟩ := h
  let π : N →ₗ[ℤ] N := LinearMap.id - U.comp L
  have hπ : LinearMap.ker π = LinearMap.range U := by
    ext y
    change y - U (L y) = 0 ↔ ∃ x, U x = y
    constructor
    · exact fun h => ⟨L y,(sub_eq_zero.mp h).symm⟩
    · rintro ⟨x,rfl⟩
      rw [show L (U x) = x from LinearMap.congr_fun hL x, sub_self]
  exact Module.Free.of_equiv (π.quotKerEquivRange.symm.trans
    (Submodule.quotEquivOfEq _ _ hπ))

theorem complement_size [Module.Finite ℤ N] (hu : Function.Injective U) :
    finrank ℤ (Complement U) + finrank ℤ M = finrank ℤ N := by
  simpa only [LinearMap.finrank_range_of_inj hu] using
    (LinearMap.range U).finrank_quotient_add_finrank

theorem split_injective (hu : ∃ L : N →ₗ[ℤ] M, L.comp U = LinearMap.id) :
    Function.Injective U := by
  obtain ⟨L,hL⟩ := hu
  exact Function.LeftInverse.injective (g := L) (fun x => LinearMap.congr_fun hL x)

/-- Evaluate an exact polynomial relation at zero after clearing the prime-to-`m`
denominator. This detects the independent coordinates in the quotient. -/
theorem CyclicAt.detect [Module.Finite ℤ M] [Module.Free ℤ M]
    (H : CyclicAt m T P v) (hm : ¬ m ∣ 1) (a : Fin b → ℤ) (x y : M)
    (ha : (∑ i, a i • v i) = T x + m • y)
    (i : Fin b) (c : ℤ) (hc : c ∣ m) (hi : c ∣ (P i).eval 0) : c ∣ a i := by
  obtain ⟨d,hd,h⟩ := H.clear
  obtain ⟨f,hf⟩ := h x
  obtain ⟨g,hg⟩ := h y
  let A := fun j => C (d * a j) - X * f j - C m * g j
  have hA : (∑ j, aeval T (A j) (v j)) = 0 := by
    simp only [A, map_sub, LinearMap.sub_apply, map_mul, Module.End.mul_apply,
      apply_const, aeval_X, sum_sub_distrib]
    rw [← Finset.smul_sum, ← map_sum, ← Finset.smul_sum, hf, hg, ha, smul_add,
      map_smul, smul_comm m d, add_sub_cancel_left, sub_self]
  have he := dvd_trans hi (eval_dvd (H.relation hm A hA i))
  simp only [A, eval_sub, eval_C, eval_mul, eval_X, zero_mul, sub_zero] at he
  have hda : c ∣ d * a i := (dvd_sub_left (dvd_mul_of_dvd_left hc _)).mp he
  have hh := dvd_sub hda (dvd_mul_of_dvd_left (dvd_trans hc hd) (a i))
  simpa only [sub_mul, one_mul, sub_sub_cancel] using hh

/-- The image of the down kernel inside the complementary lattice. -/
abbrev residueKernel (U : M →ₗ[ℤ] N) (D : N →ₗ[ℤ] M) : Submodule ℤ (Complement U) :=
  (LinearMap.ker D).map (project U)

theorem CyclicAt.liftData [Module.Finite ℤ M] [Module.Free ℤ M]
    (H : CyclicAt m (D.comp U) P v) (hm : ¬ m ∣ 1)
    (hc : ∀ i j, i ≤ j → P j ∣ P i) (hd : Function.Surjective D)
    {w : Fin b → N} (hw : ∀ i, D (w i) = v i) :
    LiftData m (residueKernel U D) (fun i => (P i).eval 0) (fun i => project U (w i)) := by
  refine ⟨fun i j hij => eval_dvd (hc i j hij), ?_, ?_, ?_⟩
  · intro i
    let x := aeval (D.comp U) (P i).divX (v i)
    refine ⟨U x + (P i).eval 0 • w i, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_add, map_smul, hw]
      have h := H.kill i
      rw [apply_split] at h
      exact h
    · rw [map_add, project_up, zero_add, map_smul]
  · intro y
    obtain ⟨y,rfl⟩ := (LinearMap.range U).mkQ_surjective y
    obtain ⟨f,z,h⟩ := H.span (D y)
    obtain ⟨t,ht⟩ := hd z
    let x := ∑ i, aeval (D.comp U) (f i).divX (v i)
    let a := fun i => (f i).eval 0
    have he : D (U x) + (∑ i, a i • v i) + m • z = D y := by
      simp_rw [apply_split (D.comp U) (f _) (v _)] at h
      rw [Finset.sum_add_distrib, ← map_sum] at h
      exact h
    refine ⟨a, project U t, y - (∑ i, a i • w i) - m • t - U x, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, map_sub, map_sub, map_sum, map_smul, ht, ← he]
      simp_rw [map_smul, hw]
      abel
    · rw [map_sub, project_up, sub_zero, map_sub, map_sub, map_sum, map_smul]
      simp_rw [map_smul]
  · intro a z h i c hcm hci
    obtain ⟨y,rfl⟩ := (LinearMap.range U).mkQ_surjective z
    obtain ⟨k,hk,hq⟩ := h
    have hzero : project U ((∑ j, a j • w j) - m • y - k) = 0 := by
      rw [map_sub, map_sub, map_sum, map_smul]
      simp_rw [map_smul]
      exact sub_eq_zero.mpr hq.symm
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hzero
    apply H.detect hm a x (D y) _ i c hcm hci
    rw [LinearMap.comp_apply, hx, map_sub, map_sub, map_sum, map_smul, LinearMap.mem_ker.mp hk,
      sub_zero, sub_add_cancel]
    simp_rw [map_smul, hw]

/-- Replace arbitrary down lifts by lifts whose images span the complementary lattice. -/
theorem adjusted_lifts {S : Finset (Fin b)} {u : Fin b → N} (hu : ∀ i, D (u i) = v i)
    (h : Adapted m (residueKernel U D) S (fun i => project U (u i))) :
    ∃ w : Fin b → N, (∀ i, D (w i) = v i) ∧
      ∀ y, ∃ (a : Fin b → ℤ) (x : M) (z : N), (∑ i ∈ S, a i • w i) + U x + m • z = y := by
  obtain ⟨t,ht,hs⟩ := h
  choose k hk he using fun i => Submodule.mem_map.mp (ht i)
  let w := fun i => k i + u i
  have hw : ∀ i, D (w i) = v i := by
    intro i
    simp only [w, map_add, LinearMap.mem_ker.mp (hk i), zero_add, hu]
  have hw' : ∀ i, project U (w i) = t i := by
    intro i
    rw [show w i = k i + u i from rfl, map_add, he, sub_add_cancel]
  refine ⟨w, hw, ?_⟩
  intro y
  obtain ⟨a,z,hz⟩ := hs (project U y)
  obtain ⟨z,rfl⟩ := (LinearMap.range U).mkQ_surjective z
  have hq : project U (y - ((∑ i ∈ S, a i • w i) + m • z)) = 0 := by
    rw [map_sub, map_add, map_sum, map_smul]
    simp_rw [map_smul, hw']
    exact sub_eq_zero.mpr hz.symm
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
  exact ⟨a,x,z,by rw [hx]; abel⟩

/-- Multiply the polynomials indexed by `S` by `X`. -/
def extendPolys (S : Finset (Fin b)) (P : Fin b → ℤ[X]) (i : Fin b) : ℤ[X] :=
  if i ∈ S then P i * X else P i

theorem extendPolys_size (S : Finset (Fin b)) (hP : ∀ i, (P i).Monic) :
    (∑ i, (extendPolys S P i).natDegree) = (∑ i, (P i).natDegree) + S.card := by
  have h : ∀ i, (extendPolys S P i).natDegree = (P i).natDegree + if i ∈ S then 1 else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [extendPolys, if_pos hi, if_pos hi, natDegree_mul_X (hP i).ne_zero]
    · rw [extendPolys, if_neg hi, if_neg hi, add_zero]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_univ_mem, Nat.cast_id]

/-- The new strings consist of the old strings pushed up by `U`, with one
extra initial vector for each chosen index. -/
theorem CyclicAt.extend (H : CyclicAt m (D.comp U) P v)
    (S : Finset (Fin b)) (hs : finrank ℤ M + S.card = finrank ℤ N)
    (w : Fin b → N) (hw : ∀ i, D (w i) = v i)
    (hspan : ∀ y, ∃ (a : Fin b → ℤ) (x : M) (z : N),
      (∑ i ∈ S, a i • w i) + U x + m • z = y) :
    CyclicAt m (U.comp D) (extendPolys S P) (fun i => if i ∈ S then w i else U (v i)) := by
  have hu : ∀ (f : ℤ[X]) (x : M),
      aeval (U.comp D) f (U x) = U (aeval (D.comp U) f x) :=
    aeval_intertwines U (fun _ => rfl)
  have h₁ : ∀ (f : ℤ[X]) i, aeval (U.comp D) (f * X) (w i) =
      U (aeval (D.comp U) f (v i)) := by
    intro f i
    rw [map_mul, Module.End.mul_apply, aeval_X, LinearMap.comp_apply, hw, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold extendPolys
    split
    · exact (H.monic i).mul monic_X
    · exact H.monic i
  · rw [extendPolys_size S H.monic, H.size, hs]
  · intro i
    by_cases hi : i ∈ S
    · rw [extendPolys, if_pos hi, if_pos hi, h₁, H.kill, map_zero]
    · rw [extendPolys, if_neg hi, if_neg hi, hu, H.kill, map_zero]
  · intro y
    obtain ⟨a,x,z,hy⟩ := hspan y
    obtain ⟨f,t,hx⟩ := H.span x
    let g := fun i => if i ∈ S then C (a i) + f i * X else f i
    have hterm : ∀ i, aeval (U.comp D) (g i) (if i ∈ S then w i else U (v i)) =
        (if i ∈ S then a i • w i else 0) + U (aeval (D.comp U) (f i) (v i)) := by
      intro i
      by_cases hi : i ∈ S
      · simp only [g, if_pos hi, map_add, LinearMap.add_apply, apply_const, h₁]
      · simp only [g, if_neg hi, hu, zero_add]
    refine ⟨g, U t + z, ?_⟩
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← map_sum, ← Finset.sum_filter, Finset.filter_univ_mem,
      smul_add, ← map_smul, add_assoc, ← add_assoc (U _), ← map_add, hx, ← add_assoc, hy]

/-- Lifting with an arbitrary valid choice of complementary basis. -/
theorem CyclicAt.lift_of_adapted [Module.Finite ℤ N]
    (H : CyclicAt m (D.comp U) P v) (hu : Function.Injective U)
    (hb : finrank ℤ (Complement U) ≤ b) {u : Fin b → N} (hw : ∀ i, D (u i) = v i)
    (ha : Adapted m (residueKernel U D) (prefixSet b (finrank ℤ (Complement U)))
      (fun i => project U (u i))) :
    ∃ v', CyclicAt m (U.comp D)
      (extendPolys (prefixSet b (finrank ℤ (Complement U))) P) v' := by
  obtain ⟨w,h₁,h₂⟩ := adjusted_lifts hw ha
  exact ⟨_, H.extend _ (by rw [card_prefixSet hb, add_comm, complement_size hu]) w h₁ h₂⟩

/-- Prime-local lifting for split up maps and surjective down maps. The factors
are in reverse divisibility order, with trailing ones for padding. -/
theorem CyclicAt.lift_prime [Module.Finite ℤ M] [Module.Free ℤ M]
    [Module.Finite ℤ N] [Module.Free ℤ N] {p : ℕ}
    (H : CyclicAt p (D.comp U) P v) (hp : p.Prime)
    (hu : ∃ L : N →ₗ[ℤ] M, L.comp U = LinearMap.id) (hd : Function.Surjective D)
    (hc : ∀ i j, i ≤ j → P j ∣ P i) (hb : finrank ℤ (Complement U) ≤ b) :
    ∃ v', CyclicAt p (U.comp D)
      (extendPolys (prefixSet b (finrank ℤ (Complement U))) P) v' := by
  letI := split_free hu
  choose u hw using fun i => hd (v i)
  have L := H.liftData (Nat.prime_iff_prime_int.mp hp).not_dvd_one hc hd hw
  exact H.lift_of_adapted (split_injective hu) hb hw (L.adapt_prime hp hb)

/-- The number of factors requiring a nonunit lift is bounded by the complementary rank. -/
theorem CyclicAt.forced_index [Module.Finite ℤ M] [Module.Free ℤ M]
    [Module.Finite ℤ N] [Module.Free ℤ N] {p : ℕ}
    (H : CyclicAt p (D.comp U) P v) (hp : p.Prime)
    (hu : ∃ L : N →ₗ[ℤ] M, L.comp U = LinearMap.id) (hd : Function.Surjective D)
    (hc : ∀ i j, i ≤ j → P j ∣ P i) (i : Fin b) (hi : (p : ℤ) ∣ (P i).eval 0) :
    i.val < finrank ℤ (Complement U) := by
  letI := split_free hu
  choose u hw using fun i => hd (v i)
  exact (H.liftData (Nat.prime_iff_prime_int.mp hp).not_dvd_one hc hd hw).index_lt hp i hi

end Critical
