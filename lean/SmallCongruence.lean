import SmallBinary

/-!
# The binary weight congruence

We count active incidences first with unit weight, then weighted by the
number of active lines in the block or star. The difference between the
two ranks is `r w` in both counts. Evenness of all block and star counts
therefore implies `8 ∣ r w`.
-/

namespace TorsionRealization.Small.Diagram
noncomputable section
open Finset
open scoped Classical

variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {r : ℕ}
  {A : Type*} [AddCommGroup A] (D : Diagram r P V B)

def occupancy (a : V → A) (b : B) := (D.block b ∩ active a).card

theorem count_upper (a : V → A) (b : B) :
    ((active a).filter fun e => b ∈ D.upper e).card = D.occupancy a b := by
  unfold occupancy
  congr 1
  ext e
  simp [and_comm]

theorem count_line (a : V → A) (i : P) :
    ((active a).filter fun e => i ∈ D.line e).card = D.valence a i := by
  unfold valence
  congr 1
  ext e
  simp [and_comm]

theorem occupancy_sum (a : V → A) :
    ∑ b, D.occupancy a b = (∑ i, D.valence a i) + r * (active a).card := by
  simp_rw [← D.count_upper, ← D.count_line]
  rw [← card_fibers (active a) D.upper, ← card_fibers (active a) D.line]
  simp_rw [D.upper_card, sum_add_distrib]
  simp [add_comm, mul_comm]

theorem occupancy_transfer {a : V → A} {e : V} (he : a e ≠ 0) :
    ∑ b ∈ D.upper e, D.occupancy a b = (∑ i ∈ D.line e, D.valence a i) + r := by
  let w (f : V) := if f ∈ active a then 1 else (0 : ℕ)
  have hsum (s : Finset V) : ∑ f ∈ s, w f = (s ∩ active a).card := by
    unfold w
    rw [← sum_filter]
    have h : s.filter (fun f => f ∈ active a) = s ∩ active a := by ext; simp
    rw [h]
    simp
  have h := D.transfer e w
  simp_rw [hsum, D.live_inter] at h
  simpa [occupancy, valence, w, he] using h

theorem occupancy_square (a : V → A) :
    ∑ b, D.occupancy a b * D.occupancy a b =
      (∑ i, D.valence a i * D.valence a i) + r * (active a).card := by
  have h : ∑ e ∈ active a, ∑ b ∈ D.upper e, D.occupancy a b =
      ∑ e ∈ active a, ((∑ i ∈ D.line e, D.valence a i) + r) :=
    sum_congr rfl fun _ he => D.occupancy_transfer (mem_active.mp he)
  rw [sum_add_distrib, sum_fibers (active a) D.upper, sum_fibers (active a) D.line] at h
  simpa only [D.count_upper, D.count_line, nsmul_eq_mul, Nat.cast_id, sum_const,
    mul_comm (active a).card r] using h

variable {D} {a : V → ZMod 2}

theorem Solution.occupancy_even (ha : D.Solution a) (b : B) : Even (D.occupancy a b) := by
  have hsum : ∑ e ∈ D.block b ∩ active a, a e = ∑ e ∈ D.block b, a e := by
    apply sum_subset inter_subset_left
    intro e he hn
    by_contra he'
    exact hn (mem_inter.mpr ⟨he, mem_active.mpr he'⟩)
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [ha b, sum_eq_card_nsmul (b := 1) (fun _ he =>
    h1 _ (mem_active.mp (mem_inter.mp he).2)), nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff] at hsum
  exact even_iff_two_dvd.mpr hsum

private theorem even_square_sum {I : Type} [Fintype I] (f : I → ℕ) (hf : ∀ i, Even (f i)) :
    (8 : ℤ) ∣ (∑ i, (f i : ℤ) * f i) - 2 * ∑ i, (f i : ℤ) := by
  rw [mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (hf i)
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Int.even_mul_pred_self k)
  refine ⟨m, ?_⟩
  rw [hk]
  push_cast
  linear_combination 4 * hm

theorem Solution.binary_weight (ha : D.Solution a) : 8 ∣ r * (active a).card := by
  have h₁ : ∑ b, (D.occupancy a b : ℤ) =
      (∑ i, (D.valence a i : ℤ)) + (r : ℤ) * (active a).card := by
    exact_mod_cast D.occupancy_sum a
  have h₂ : ∑ b, (D.occupancy a b : ℤ) * D.occupancy a b =
      (∑ i, (D.valence a i : ℤ) * D.valence a i) + (r : ℤ) * (active a).card := by
    exact_mod_cast D.occupancy_square a
  have ho := even_square_sum _ ha.occupancy_even
  have hs := even_square_sum _ ha.binary_even
  rw [h₁, h₂] at ho
  rw [← Int.natCast_dvd_natCast]
  push_cast
  omega

theorem Solution.ten_weight {D : Diagram 10 P V B} (ha : D.Solution a) :
    4 ∣ (active a).card := by
  have := ha.binary_weight
  omega

end
end TorsionRealization.Small.Diagram
