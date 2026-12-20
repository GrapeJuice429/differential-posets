import TowerFixedFusion
import TowerUyarGraph

/-!
# Consequences of no fusion for supports in the coset actions

The proofs use the class-function relation and the coset counts. They do
not use any branching rule or identification of the groups as wreath products.
-/
namespace Critical.Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem dual_extension (ht : IsDualTower i r) (hr : 0 < r) {m n : ℕ} (h : m ≤ n)
    (χ : G m → ℂ) (hχ : IsClassFunction χ) :
    ∃ ψ : G n → ℂ, IsClassFunction ψ ∧ ψ ∘ embed i h = χ := by
  induction h with
  | refl => exact ⟨χ,hχ,by simp [embed,Nat.leRecOn_self]⟩
  | @step n h ih =>
    obtain ⟨ψ,hψ,e⟩ := ih
    obtain ⟨ω,hω,f⟩ := dual_restriction_onto ht hr n ψ hψ
    refine ⟨ω,hω,?_⟩
    rw [embed,Nat.leRecOn_succ h]
    exact (congrArg (fun z => z ∘ embed i h) f).trans e

/-- No two conjugacy classes at any lower rank fuse under the composite inclusion. -/
theorem dual_no_fusion (ht : IsDualTower i r) (hr : 0 < r) {m n : ℕ} (h : m ≤ n)
    (x y : G m) : IsConj (embed i h x) (embed i h y) ↔ IsConj x y :=
  no_fusion_of_class_extension _ (dual_extension ht hr h) x y

theorem fixed_conjugate {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    (j : A →* B) (hj : Function.Injective j) {x y : B} (he : IsConj x y) :
    fixed j x = fixed j y := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp he
  have e := class_induced j (fun _ => 1) g⁻¹ x
  rw [inv_inv,induce_one _ hj,induce_one _ hj] at e
  exact_mod_cast e.symm

/-- Every coset fixed count is divisible by r, including the case of no fixed points. -/
theorem dual_fixed_dvd (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) (x : G (n+1)) :
    r ∣ fixed (i n) x := by
  have hi := dual_map_injective ht hr
  induction n
  all_goals
    by_cases hx : fixed (i _) x = 0
    · rw [hx]; exact dvd_zero r
    obtain ⟨g,a,ha⟩ := (fixed_pos_iff _ _).mp (Nat.pos_of_ne_zero hx)
    rw [fixed_conjugate _ (hi _) (y := i _ a) (isConj_iff.mpr ⟨g⁻¹,by rwa [inv_inv]⟩)]
  · have h := ht.1 (fun _ => 1) (fun _ _ => rfl) a
    rw [induce_one _ (hi _),mul_one] at h
    rw [show fixed (i 0) (i 0 a) = r by exact_mod_cast h]
  · rename_i n ih
    rw [fixed_succ hi ht]
    exact Nat.dvd_add (ih a) (dvd_refl _)

theorem dual_moved_dvd (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) (x : G (n+1)) :
    r ∣ moved (i n) x := by
  rw [moved,index_eq (dual_map_injective ht hr) ht]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dual_fixed_dvd ht hr n x)

/-- Double-count the conjugates fixing a coset. The intersection with the
previous group is one class by the class-function argument. -/
theorem dual_class_step (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) (x : G n) :
    Nat.card {y : G (n+1) // IsConj (i n x) y} * fixed (i n) (i n x) =
      r*(n+1) * Nat.card {z : G n // IsConj x z} := by
  have hi := dual_map_injective ht hr
  have h := count_fixed_pairs (i n) (hi n) (IsConj (i n x)) (conj_class_stable (i n x))
    (fixed (i n) (i n x)) (fun _ hy => (fixed_conjugate _ (hi _) hy).symm)
  rw [index_eq hi ht,Nat.card_congr (Equiv.subtypeEquivRight (dual_no_fusion_step ht hr n x))] at h
  exact h

theorem dual_first_class_size (h0 : Fintype.card (G 0) = 1) (ht : IsDualTower i r)
    (hr : 0 < r) {a : G 1} (ha : a ≠ 1) (n : ℕ) :
    Nat.card {x : G (n+1) // IsConj (firstMap i n a) x} =
      (n+1)*Nat.card {y : G 1 // IsConj a y} := by
  have hi := dual_map_injective ht hr
  have hf (m : ℕ) : fixed (i m) (firstMap i m a) = r*m := by
    induction m with
    | zero => simpa [firstMap] using first_fixed_eq_zero (i := i) h0 ha
    | succ m ih =>
      rw [firstMap, MonoidHom.comp_apply, fixed_succ hi ht, ih, Nat.mul_succ]
  induction n with
  | zero => simp [firstMap]
  | succ n ih =>
    have h := dual_class_step ht hr (n+1) (firstMap i n a)
    rw [ih, show i (n+1) (firstMap i n a) = firstMap i (n+1) a from rfl, hf] at h
    apply Nat.eq_of_mul_eq_mul_right (show 0 < r*(n+1) from Nat.mul_pos hr (Nat.succ_pos n))
    exact h.trans (by ring)

end Critical.Gaetz
