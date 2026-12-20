import CritUnits
import TowerPowers

/-!
# Bounds for a single balanced word

The lower bound follows from the degree of the monic relation. Equality
is detected by reduction to the falling power at one prime. The rank at
that prime follows from the split injection and surjection.
-/

noncomputable section
namespace Critical
open Module Polynomial Finset

variable {p : ℕ → ℕ} {r k n m a b ℓ : ℕ} {F Q : ℤ[X]}

/-- Extend ranks by zero below the bottom level. -/
def below (p : ℕ → ℕ) (n k : ℕ) := if k ≤ n then p (n-k) else 0

/-- All gaps in the terminal interval are at least all earlier gaps. -/
def TerminalGaps (p : ℕ → ℕ) (n m : ℕ) : Prop :=
  ∀ i j, i ≤ m → m < j → j ≤ n → gap p i ≤ gap p j

theorem TerminalGaps.layer (ht : TerminalGaps p n m) (a : ℕ) :
    min (n-m) (levels p n a).card =
      ((Ico (m+1) (n+1)).filter fun i => a < gap p i).card := by
  have he : (Ico (m+1) (n+1)).card = n-m := by rw [Nat.card_Ico]; omega
  by_cases hi : ∃ i ∈ levels p n a, i ≤ m
  · obtain ⟨i,hi,him⟩ := hi
    have hall : ∀ j ∈ Ico (m+1) (n+1), a < gap p j := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
      exact lt_of_lt_of_le (mem_levels.mp hi).2 (ht i j him hj (Nat.lt_succ_iff.mp hj'))
    have hs : Ico (m+1) (n+1) ⊆ levels p n a := fun j hj =>
      mem_levels.mpr ⟨Nat.lt_succ_iff.mp (mem_Ico.mp hj).2,hall j hj⟩
    rw [filter_true_of_mem hall, ← he, min_eq_left (card_le_card hs)]
  · have hs : levels p n a = (Ico (m+1) (n+1)).filter fun i => a < gap p i := by
      ext i
      rw [mem_levels,mem_filter,mem_Ico]
      constructor
      · intro h
        exact ⟨⟨Nat.lt_of_not_ge (fun he' => hi ⟨i,mem_levels.mpr h,he'⟩),
          Nat.lt_succ_of_le h.1⟩,h.2⟩
      · intro h
        exact ⟨Nat.lt_succ_iff.mp h.1.2,h.2⟩
    rw [hs,min_eq_right ((card_filter_le _ _).trans he.le)]

theorem TerminalGaps.sum (ht : TerminalGaps p n m) :
    largest (range (n+1)) (gap p) (n-m) =
      ∑ i ∈ Ico (m+1) (n+1), gap p i := by
  rw [largest_layers (b := maxGap p n) _ _
    (fun _ hi => gap_le_maxGap _ (Nat.lt_succ_iff.mp (mem_range.mp hi)))]
  change ∑ a : Fin (maxGap p n), min (n-m) (levels p n a.val).card = _
  simp_rw [ht.layer,Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← card_filter]
  exact card_prefixSet (gap_le_maxGap p (Nat.lt_succ_iff.mp (mem_Ico.mp hi).2))

theorem centered_monic (h : F.Monic) (hp : 0 < F.natDegree) (r n : ℕ) :
    (centered r n F).Monic := by
  apply h.sub_of_left
  apply lt_of_le_of_lt degree_C_le
  rw [degree_eq_natDegree h.ne_zero]
  exact WithBot.coe_lt_coe.mpr hp

@[simp] theorem centered_degree (r n : ℕ) (F : ℤ[X]) :
    (centered r n F).natDegree = F.natDegree := natDegree_sub_C

theorem residueSum_le (p : ℕ → ℕ) (r n : ℕ) [Fact ℓ.Prime] (h : Q.Monic) :
    residueSum p r n Q ℓ ≤ largest (range (n+1)) (gap p) Q.natDegree := by
  rw [residueSum_eq,largest_layers (b := maxGap p n) _ _
    (fun _ hi => gap_le_maxGap _ (Nat.lt_succ_iff.mp (mem_range.mp hi)))]
  apply sum_le_sum
  intro a _
  have hP := levelPoly_monic p r n a.val
  have e₁ : (reducePoly ℓ Q).natDegree = Q.natDegree := h.natDegree_map (Int.castRingHom (ZMod ℓ))
  have e₂ : (reducePoly ℓ (levelPoly p r n a.val)).natDegree = (levels p n a.val).card :=
    (hP.natDegree_map (Int.castRingHom (ZMod ℓ))).trans (levelPoly_degree _ _ _ _)
  have h₁ : reducePoly ℓ Q ≠ 0 := (h.map (Int.castRingHom (ZMod ℓ))).ne_zero
  have h₂ : reducePoly ℓ (levelPoly p r n a.val) ≠ 0 :=
    (hP.map (Int.castRingHom (ZMod ℓ))).ne_zero
  apply le_min
  · exact (natDegree_le_of_dvd (gcd_dvd_right _ _) h₁).trans e₁.le
  · exact (natDegree_le_of_dvd (gcd_dvd_left _ _) h₂).trans e₂.le

theorem residueSum_congr (p : ℕ → ℕ) (r n : ℕ) [Fact ℓ.Prime]
    (he : reducePoly ℓ F = reducePoly ℓ Q) :
    residueSum p r n F ℓ = residueSum p r n Q ℓ := by
  rw [residueSum_eq,residueSum_eq,he]

theorem levelPoly_dvd_falling (p : ℕ → ℕ) (r n a : ℕ) :
    levelPoly p r n a ∣ falling r (n+1) := by
  rw [falling,← prod_range_reflect (fun i => X - C ((r : ℤ)*i)) (n+1)]
  simpa only [rootAt,Nat.add_sub_cancel] using
    (prod_dvd_prod_of_subset (levels p n a) (range (n+1))
      (fun i => X - C (rootAt r n i)) (filter_subset _ _))

theorem falling_dvd (r : ℕ) (h : m ≤ n) : falling r m ∣ falling r n :=
  prod_dvd_prod_of_subset _ _ _ (range_mono h)

theorem reduce_falling (hℓ : ℓ ∣ r) (k : ℕ) :
    reducePoly ℓ (falling r k) = X^k := by
  simpa [Walk.fallingWord_poly,reducePoly_apply] using
    (Walk.fallingWord (Nat.zero_le k)).map_poly_of_dvd hℓ

theorem reduce_word (w : Walk n n) (hw : 0 < w.downs) (hℓ : ℓ ∣ r) :
    reducePoly ℓ (centered r n (w.poly r)) = reducePoly ℓ (falling r w.downs) := by
  have he : reducePoly ℓ (w.poly r) = X^w.downs := w.map_poly_of_dvd hℓ
  rw [centered,_root_.map_sub,he,reducePoly_C,← reducePoly_eval,he,eval_pow,eval_X,
    Int.cast_mul,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hℓ,zero_mul,zero_pow hw.ne',
    _root_.map_zero,sub_zero,reduce_falling hℓ]

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module.Free ℤ (M n)]
  [∀ n, Module.Finite ℤ (M n)] (S : System M r) {s : Fin b → ℕ}

include S in
omit [∀ n, Module.Free ℤ (M n)] in
theorem sum_gaps (n : ℕ) : ∑ i ∈ range (n+1), gap (ranks M) i = ranks M n := by
  induction n with
  | zero => simp [gap_at_zero]
  | succ n ih => rw [sum_range_succ,ih,S.rank_step]

include S in
omit [∀ n, Module.Free ℤ (M n)] in
theorem sum_gaps_interval (hm : m ≤ n) :
    ranks M m + ∑ i ∈ Ico (m+1) (n+1), gap (ranks M) i = ranks M n := by
  rw [← S.sum_gaps m, sum_range_add_sum_Ico _ (Nat.succ_le_succ hm),S.sum_gaps]

/- The only gap comparison not automatic from the differential system
for an interior cut at parameter one is monotonicity from rank one on. -/
include S in
theorem terminal_gaps (h₀ : ranks M 0 = 1) (hr : 0 < r) (hm : 0 < m)
    (hg : ∀ i j, 0 < i → i ≤ j → gap (ranks M) i ≤ gap (ranks M) j) :
    TerminalGaps (ranks M) n m := by
  intro i j hi hj _
  by_cases h : i = 0
  · subst i
    exact S.gap_bound h₀ (by omega) (lt_of_lt_of_le (by omega : 1 < j-0)
      (Nat.le_mul_of_pos_left _ hr))
  · exact hg i j (Nat.pos_of_ne_zero h) (by omega)

include S in
theorem falling_rank (h₀ : ranks M 0 = 1) [Fact ℓ.Prime] (n k : ℕ) :
    residueSum (ranks M) r n (falling r k) ℓ + below (ranks M) n k = ranks M n := by
  rw [← S.mod_nullity h₀,below]
  have hp : ℓ.Prime := Fact.out
  split
  · rename_i hk
    have h := Nat.sub_le n k
    have he : LinearMap.range (aeval (S.W n) (falling r k)) = LinearMap.range (S.raise h) := by
      have ee := S.raise_lower h
      rw [Nat.sub_sub_self hk] at ee
      rw [← ee,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
        (S.lower_surjective h))]
    letI := split_free (S.raise_split h)
    rw [modDim_equiv (Submodule.quotEquivOfEq _ _ he) ℓ, modDim_free hp]
    exact complement_size (S.raise_injective h)
  · rename_i hk
    obtain ⟨q,hq⟩ := dvd_trans (levelPoly_dvd_falling (ranks M) r n 0)
      (falling_dvd r (Nat.lt_of_not_ge hk))
    have he : LinearMap.range (aeval (S.W n) (falling r k)) = ⊥ := by
      rw [hq,_root_.map_mul,S.annihilator h₀,zero_mul,LinearMap.range_zero]
    rw [modDim_equiv (Submodule.quotEquivOfEqBot _ he) ℓ, modDim_free hp,add_zero]
    rfl

theorem unit_bound (h₀ : ranks M 0 = 1) (h : F.Monic)
    (hk : F.natDegree = k) (hp : 0 < k) (hn : k ≤ n)
    (hg : TerminalGaps (ranks M) n (n-k))
    (hs : Smith (criticalMatrix (S.W n) r n F) s) :
    ranks M (n-k) ≤ unitCount s := by
  obtain ⟨ℓ,hℓ,he⟩ := (S.critical_max h₀ hs).1
  have hu := residueSum_le (ranks M) r n (ℓ := ℓ)
    (centered_monic h (hk.symm ▸ hp) r n)
  rw [centered_degree,hk,he,← Nat.sub_sub_self hn] at hu
  rw [hg.sum] at hu
  have hsum := S.sum_gaps_interval (Nat.sub_le n k)
  omega

theorem unit_upper (h₀ : ranks M 0 = 1) [Fact ℓ.Prime]
    (he : reducePoly ℓ (centered r n F) = reducePoly ℓ (falling r k))
    (hs : Smith (criticalMatrix (S.W n) r n F) s) :
    unitCount s ≤ below (ranks M) n k := by
  have h := (S.critical_max h₀ hs).2 (show residueSum (ranks M) r n (centered r n F) ℓ ∈
      {x : ℕ | ∃ q : ℕ, ∃ _ : Fact q.Prime,
        residueSum (ranks M) r n (centered r n F) q = x} from ⟨ℓ,inferInstance,rfl⟩)
  change residueSum _ _ _ _ ℓ ≤ _ at h
  rw [residueSum_congr _ _ _ he] at h
  have ha := S.falling_rank h₀ (ℓ := ℓ) n k
  have hb : ranks M n = b := hs.diagonal.rank
  have hc := unitCount_le s
  omega

theorem interior_units (h₀ : ranks M 0 = 1) (hr : 0 < r)
    (hg : ∀ i j, 0 < i → i ≤ j → gap (ranks M) i ≤ gap (ranks M) j)
    (w : Walk n n) (hw : 0 < w.downs) (hn : w.downs < n)
    (hs : Smith (criticalMatrix (S.W n) r n (w.poly r)) s) :
    ranks M (n-w.downs) ≤ unitCount s :=
  S.unit_bound h₀ (w.monic r) (w.natDegree_poly r) hw hn.le
    (S.terminal_gaps h₀ hr (Nat.sub_pos_of_lt hn) hg) hs

/-- Exact unit count for every parameter `r > 1`, also when `k > n`. -/
theorem word_units (h₀ : ranks M 0 = 1) (hr : 1 < r) (w : Walk n n) (hw : 0 < w.downs)
    (hs : Smith (criticalMatrix (S.W n) r n (w.poly r)) s) :
    unitCount s = below (ranks M) n w.downs := by
  obtain ⟨ℓ,hℓ,hℓr⟩ := Nat.exists_prime_and_dvd hr.ne'
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  apply le_antisymm (S.unit_upper h₀ (reduce_word w hw hℓr) hs)
  rw [below]
  split
  · rename_i hk
    exact S.unit_bound h₀ (w.monic r) (w.natDegree_poly r) hw hk
      (fun i j hi hj _ => S.gaps_monotone h₀ hr (by omega : i ≤ j)) hs
  · exact Nat.zero_le _

end System
end Critical
