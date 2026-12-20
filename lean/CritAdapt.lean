import CritBlocks
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Adapting lifts to a basis at a prime

In the complementary lattice `E`, the submodule `H` will be the image of
`ker D`. A lift may be altered by any element of `H` while keeping its down
image. We first prove the elementary basis-completion step over a field.
-/

noncomputable section
namespace Critical
open Module Submodule Finset

section Field

variable {K Y ι : Type} [Field K] [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

omit [Module.Finite K Y] in
theorem span_rank {I : Finset ι} {v : ι → Y} (hi : LinearIndepOn K v (I : Set ι)) :
    finrank K (span K (v '' (I : Set ι))) = I.card := by
  rw [Set.image_eq_range, finrank_span_eq_card (show LinearIndependent K
    (fun i : (I : Set ι) => v i) from hi)]
  exact Fintype.card_coe I

/-- Extend independent prescribed vectors by moving the other vectors inside `H`. -/
theorem adapt_basis (H : Submodule K Y) {S : Finset ι} (hs : S.card = finrank K Y)
    (I : Finset ι) (hi : I ⊆ S) (v : ι → Y)
    (hind : LinearIndepOn K v (I : Set ι))
    (hrest : ∀ i ∉ I, v i ∈ H)
    (hspan : span K (v '' (I : Set ι)) ⊔ H = ⊤) :
    ∃ w : ι → Y, (∀ i, w i - v i ∈ H) ∧ span K (w '' (S : Set ι)) = ⊤ := by
  classical
  by_cases he : I = S
  · subst I
    exact ⟨v, by simp, eq_top_of_finrank_eq ((span_rank hind).trans hs)⟩
  have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨hi,he⟩
  obtain ⟨j,hj,hji⟩ := Finset.exists_of_ssubset hlt
  have hn : ¬ H ≤ span K (v '' (I : Set ι)) := by
    intro h
    rw [sup_eq_left.mpr h] at hspan
    have hdim := span_rank hind
    rw [hspan, finrank_top, ← hs] at hdim
    exact (Finset.card_lt_card hlt).ne hdim.symm
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ (H : Set Y) ⊆
    (span K (v '' (I : Set ι)) : Set Y) from hn)
  let v' := Function.update v j y
  have heq : Set.EqOn v v' (I : Set ι) := by
    intro k hk
    exact (Function.update_of_ne (show k ≠ j from fun e => hji (e ▸ hk)) y v).symm
  have hi' : LinearIndepOn K v' (↑(insert j I : Finset ι) : Set ι) := by
    rw [Finset.coe_insert]
    apply (hind.congr heq).insert
    rw [← heq.image_eq]
    simpa [v'] using hy'
  have hr' : ∀ i ∉ insert j I, v' i ∈ H := by
    intro i h
    simp only [mem_insert, not_or] at h
    rw [show v' i = v i from Function.update_of_ne h.1 _ _]
    exact hrest i h.2
  have hs' : span K (v' '' (↑(insert j I : Finset ι) : Set ι)) ⊔ H = ⊤ := by
    apply top_unique
    rw [← hspan, heq.image_eq]
    exact sup_le_sup_right (span_mono (Set.image_mono
      (Finset.coe_subset.mpr (Finset.subset_insert _ _)))) H
  obtain ⟨w,hw,hw'⟩ := adapt_basis H hs (insert j I) (Finset.insert_subset hj hi) v' hi' hr' hs'
  refine ⟨w, ?_, hw'⟩
  intro i
  by_cases hij : i = j
  · subst i
    have h := hw j
    simp only [v', Function.update_self] at h
    exact H.sub_mem (by simpa using H.add_mem h hy) (hrest j hji)
  · simpa [v', hij] using hw i
termination_by S.card - I.card
decreasing_by
  classical
  have := Finset.card_lt_card hlt
  rw [Finset.card_insert_of_notMem hji]
  omega

end Field

section Mod

variable {E : Type} [AddCommGroup E] {p : ℕ}

/-- Reduction map, with its integer-linear structure. -/
def reduction (E : Type) [AddCommGroup E] (p : ℕ) : E →ₗ[ℤ] ModN E p :=
  (LinearMap.range (LinearMap.lsmul ℤ E p)).mkQ

theorem reduction_surjective (E : Type) [AddCommGroup E] (p : ℕ) :
    Function.Surjective (reduction E p) := Submodule.mkQ_surjective _

theorem reduction_eq_zero (x : E) :
    reduction E p x = 0 ↔ ∃ z : E, (p : ℤ) • z = x := by
  exact Submodule.Quotient.mk_eq_zero _

theorem reduction_kill (p : ℕ) (x : E) : reduction E p ((p : ℤ) • x) = 0 :=
  (reduction_eq_zero _).mpr ⟨x,rfl⟩

theorem finrank_modN (E : Type) [AddCommGroup E] [Module.Free ℤ E]
    [Module.Finite ℤ E] (p : ℕ) [Fact p.Prime] :
    finrank (ZMod p) (ModN E p) = finrank ℤ E := by
  rw [finrank_eq_card_basis (ModN.basis (finBasis ℤ E)), Fintype.card_fin]

/-- A finite prefix of a fixed index set, used for padding the shorter presentations by ones. -/
def prefixSet (b g : ℕ) : Finset (Fin b) := Finset.univ.filter fun i => i.val < g

@[simp] theorem mem_prefixSet {b g : ℕ} {i : Fin b} : i ∈ prefixSet b g ↔ i.val < g := by
  simp [prefixSet]

theorem card_prefixSet {b g : ℕ} (h : g ≤ b) : (prefixSet b g).card = g := by
  rcases h.eq_or_lt with he|hlt
  · subst g
    have : prefixSet b b = Finset.univ := by ext i; simp [i.isLt]
    rw [this, Finset.card_fin]
  · have : prefixSet b g = Finset.Iio (⟨g,hlt⟩ : Fin b) := by
      ext i
      rw [mem_prefixSet, Finset.mem_Iio]
      rfl
    rw [this, Fin.card_Iio]

/-- The input for the right-exact-sequence argument. The constants `d` are
in *reverse* divisibility order, so the nonunits form an initial interval. -/
structure LiftData {b : ℕ} (m : ℤ) (H : Submodule ℤ E) (d : Fin b → ℤ)
    (v : Fin b → E) : Prop where
  chain : ∀ i j, i ≤ j → d j ∣ d i
  multiples : ∀ i, d i • v i ∈ H
  span : ∀ y, ∃ (a : Fin b → ℤ) (z : E), y - (∑ i, a i • v i) - m • z ∈ H
  detect : ∀ a : Fin b → ℤ, ∀ z, (∑ i, a i • v i) - m • z ∈ H →
    ∀ i, ∀ c : ℤ, c ∣ m → c ∣ d i → c ∣ a i

/-- The result required by cyclic lifting. -/
def Adapted {b : ℕ} (m : ℤ) (H : Submodule ℤ E) (S : Finset (Fin b))
    (v : Fin b → E) : Prop :=
  ∃ w : Fin b → E, (∀ i, w i - v i ∈ H) ∧
    ∀ y, ∃ (a : Fin b → ℤ) (z : E), (∑ i ∈ S, a i • w i) + m • z = y

theorem finset_span_coefficients {ι K Y : Type} [Semiring K] [AddCommMonoid Y] [Module K Y]
    (v : ι → Y) (S : Finset ι) (y : Y) (hy : y ∈ span K (v '' (S : Set ι))) :
    ∃ a : ι → K, (∑ i ∈ S, a i • v i) = y := by
  classical
  obtain ⟨a,ha⟩ := (Fintype.mem_span_image_iff_exists_fun K).mp hy
  let b : ι → K := fun i => if h : i ∈ S then a ⟨i,h⟩ else 0
  refine ⟨b, ?_⟩
  rw [Finset.sum_subtype (p := fun i => i ∈ (S : Set ι)) (F := inferInstanceAs (Fintype S)) S (fun _ => Iff.rfl) (fun i => b i • v i)]
  simpa [b] using ha

theorem adapted_of_mod_span {b : ℕ} {H : Submodule ℤ E} {v : Fin b → E} {S : Finset (Fin b)}
    (w : Fin b → ModN E p)
    (hw : ∀ i, w i - reduction E p (v i) ∈ H.map (reduction E p))
    (hs : span (ZMod p) (w '' (S : Set (Fin b))) = ⊤) :
    Adapted p H S v := by
  choose u hu hq using fun i => Submodule.mem_map.mp (hw i)
  refine ⟨fun i => u i + v i, fun i => by simpa using hu i, ?_⟩
  intro y
  obtain ⟨a,ha⟩ := finset_span_coefficients w S (reduction E p y)
    (by rw [hs]; exact mem_top)
  choose c hc using fun i => ZMod.intCast_surjective (a i)
  let x := ∑ i ∈ S, c i • (u i + v i)
  have hx : reduction E p x = reduction E p y := by
    rw [← ha]
    unfold x
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_add, hq, sub_add_cancel, ← hc, Int.cast_smul_eq_zsmul]
  have hzero : reduction E p (y - x) = 0 := by rw [map_sub, hx, sub_self]
  obtain ⟨z,hz⟩ := (reduction_eq_zero _).mp hzero
  exact ⟨c,z,by rw [hz, add_sub_cancel]⟩

namespace LiftData

variable {b : ℕ} {H : Submodule ℤ E} {v : Fin b → E} {d : Fin b → ℤ}

/-- Generators whose orders are divisible by `p` give independent residue classes. -/
theorem independent (L : LiftData p H d v) :
    LinearIndepOn (ZMod p) (fun i => reduction E p (v i)) {i | (p : ℤ) ∣ d i} := by
  rw [linearIndepOn_iff'']
  intro t a ht ha hzero i hi
  choose c hc using fun i => ZMod.intCast_surjective (a i)
  have hq : reduction E p (∑ i, c i • v i) = 0 := by
    rw [map_sum]
    simp_rw [map_smul, ← Int.cast_smul_eq_zsmul (ZMod p), hc]
    rw [← Finset.sum_subset (Finset.subset_univ t) (fun j _ hj => by rw [ha j hj,zero_smul])]
    exact hzero
  obtain ⟨z,hz⟩ := (reduction_eq_zero _).mp hq
  have h := L.detect c z (by rw [hz,sub_self]; exact H.zero_mem) i p (dvd_refl p.cast) (ht hi)
  rw [← hc, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

variable [Module.Free ℤ E] [Module.Finite ℤ E]

/-- Every nonunit constant at `p` must be paired at the new rank. -/
theorem index_lt (hp : p.Prime) (L : LiftData p H d v)
    (j : Fin b) (hj : (p : ℤ) ∣ d j) : j.val < finrank ℤ E := by
  letI : Fact p.Prime := ⟨hp⟩
  have hi : LinearIndepOn (ZMod p) (fun i => reduction E p (v i))
      ((Finset.Iic j : Finset (Fin b)) : Set (Fin b)) :=
    L.independent.mono (fun i h => dvd_trans hj (L.chain i j (Finset.mem_Iic.mp h)))
  have hle := Submodule.finrank_le (Submodule.span (ZMod p)
    ((fun i => reduction E p (v i)) '' ((Finset.Iic j : Finset (Fin b)) : Set (Fin b))))
  have hdim := span_rank (K := ZMod p) (I := Finset.Iic j) (v := fun i => reduction E p (v i)) hi
  rw [hdim, Fin.card_Iic, finrank_modN] at hle
  exact hle

set_option maxHeartbeats 600000 in
/-- A basis modulo `p` compatible with the prescribed images in the quotient by `H`. -/
theorem adapt_prime (hp : p.Prime) (L : LiftData p H d v) (hb : finrank ℤ E ≤ b) :
    Adapted p H (prefixSet b (finrank ℤ E)) v := by
  letI : Fact p.Prime := ⟨hp⟩
  let S := prefixSet b (finrank ℤ E)
  let I := Finset.univ.filter fun i => (p : ℤ) ∣ d i
  let q := reduction E p
  let V := fun i => q (v i)
  let K : Submodule (ZMod p) (ModN E p) := AddSubgroup.toZModSubmodule p (H.map q).toAddSubgroup
  have hs : S.card = finrank (ZMod p) (ModN E p) := by rw [finrank_modN]; exact card_prefixSet hb
  have hi : I ⊆ S := fun i h => mem_prefixSet.mpr (L.index_lt hp i (Finset.mem_filter.mp h).2)
  have hind : LinearIndepOn (ZMod p) V (I : Set (Fin b)) :=
    L.independent.mono fun i h => (Finset.mem_filter.mp h).2
  have hrest : ∀ i ∉ I, V i ∈ K := by
    intro i h
    have hd : ¬ (p : ℤ) ∣ d i := fun hi => h (Finset.mem_filter.mpr ⟨mem_univ _,hi⟩)
    obtain ⟨a,c,he⟩ := prime_coprime_int hp hd
    have hmem : c • d i • v i ∈ H := H.smul_mem _ (L.multiples i)
    change q (v i) ∈ H.map q
    refine ⟨_,hmem,?_⟩
    have hz : q ((p : ℤ) • a • v i) = 0 := reduction_kill _ _
    calc
      q (c • d i • v i) = q ((p : ℤ) • a • v i + c • d i • v i) := by rw [map_add, hz, zero_add]
      _ = V i := by rw [← mul_smul, ← mul_smul, ← add_smul, mul_comm (p : ℤ), he, one_smul]
  have hspan : Submodule.span (ZMod p) (V '' (I : Set (Fin b))) ⊔ K = ⊤ := by
    let W := Submodule.span (ZMod p) (V '' (I : Set (Fin b))) ⊔ K
    have hv : ∀ i, V i ∈ W := by
      intro i
      by_cases h : i ∈ I
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i,h,rfl⟩)
      · exact Submodule.mem_sup_right (hrest i h)
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := reduction_surjective E p y
    obtain ⟨a,z,hz⟩ := L.span x
    have hmem : q (x - (∑ i, a i • v i) - (p : ℤ) • z) ∈ W :=
      Submodule.mem_sup_right (show q _ ∈ H.map q from ⟨_,hz,rfl⟩)
    rw [map_sub, show q ((p : ℤ) • z) = 0 from reduction_kill _ _, sub_zero,
      map_sub, map_sum] at hmem
    have hsum : (∑ i, q (a i • v i)) ∈ W := by
      apply W.sum_mem
      intro i _
      rw [map_smul]
      exact W.toAddSubgroup.zsmul_mem (hv i) (a i)
    simpa only [sub_add_cancel] using W.add_mem hmem hsum
  obtain ⟨w,hw,hw'⟩ := adapt_basis K hs I hi V hind hrest hspan
  exact adapted_of_mod_span w hw hw'

end LiftData
end Mod
end Critical
