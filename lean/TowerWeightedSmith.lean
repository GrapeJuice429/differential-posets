import TowerLowRanks
import TowerYoungSmith

/-!
# Polynomial Smith form for all ranks of a weighted Young product

In two colors the unit factor in rank one forces an integral cyclic
vector. The determinant and scalar product with the weight vector would
both have to be units. The sum-of-squares identity then forces both
weights to equal one.
-/

noncomputable section
namespace Critical.Young
open Polynomial Gaetz
open scoped Classical

theorem unit_square {x : ℤ} (h : x ∣ 1) : x^2 = 1 := by
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h) with rfl|rfl <;> norm_num

theorem planar_obstruction {s t u v a b c d : ℤ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (h₀ : a*u + b*(s*(s*u+t*v)) = 1) (h₁ : a*v + b*(t*(s*u+t*v)) = 0)
    (h₂ : c*u + d*(s*(s*u+t*v)) = 0) (h₃ : c*v + d*(t*(s*u+t*v)) = 1) :
    s = 1 ∧ t = 1 := by
  have hdet : (a*d-c*b)*(u*t-v*s)*(s*u+t*v) = 1 := by
    calc
      _ = (a*u+b*(s*(s*u+t*v)))*(c*v+d*(t*(s*u+t*v))) -
          (a*v+b*(t*(s*u+t*v)))*(c*u+d*(s*(s*u+t*v))) := by ring
      _ = 1 := by rw [h₀,h₁,h₂,h₃]; norm_num
  have hA : (u*t-v*s)^2 = 1 :=
    unit_square ⟨(a*d-c*b)*(s*u+t*v),hdet.symm.trans (by ring)⟩
  have hB : (s*u+t*v)^2 = 1 :=
    unit_square ⟨(a*d-c*b)*(u*t-v*s),hdet.symm.trans (mul_comm _ _)⟩
  have hq : (s^2+t^2)*(u^2+v^2) = 2 := by
    calc
      _ = (u*t-v*s)^2+(s*u+t*v)^2 := by ring
      _ = 2 := by rw [hA,hB]; norm_num
  have hv : 1 ≤ u^2+v^2 := by
    by_contra! h
    have hz : u^2+v^2 = 0 := by nlinarith [sq_nonneg u,sq_nonneg v]
    rw [hz,mul_zero] at hq
    omega
  have hle := mul_le_mul_of_nonneg_left hv (show 0 ≤ s^2+t^2 from add_nonneg
    (sq_nonneg _) (sq_nonneg _))
  rw [hq,mul_one] at hle
  constructor <;> nlinarith [sq_nonneg (s-1),sq_nonneg (t-1)]

theorem two_necessary (d : Fin 2 → ℕ) (hd : ∀ j, 0 < d j) (h : PolynomialSmith (W d 1)) :
    ∀ j, d j = 1 := by
  let A := coloredBox (0 : Fin 2)
  let B := coloredBox (1 : Fin 2)
  let E := Pi.basisFun ℤ (DiagramsAt 2 1)
  have hab : A ≠ B := fun e => zero_ne_one ((coloredBox_bijective _).1 e)
  have hne : E.repr (W d 1 (E A)) B ≠ 0 := by
    simp only [E,Pi.basisFun_repr,Pi.basisFun_apply]
    change W d 1 (basis A) B ≠ 0
    rw [rank_one_basis]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (hd _).ne') (Nat.cast_ne_zero.mpr (hd _).ne')
  obtain ⟨x,hx⟩ := Pencil.cyclic_of_two h (ranks_one _) hab hne
  have span (y : Level 2 1) : ∃ a b : ℤ, a • x + b • W d 1 x = y := by
    obtain ⟨f,hf⟩ := hx y
    obtain ⟨a,b,he⟩ := reduce_rank_one d x f
    exact ⟨a,b,he.symm.trans hf⟩
  obtain ⟨a,b,ha⟩ := span (basis A)
  obtain ⟨u,v,hu⟩ := span (basis B)
  have ha₀ := congrFun ha A
  have ha₁ := congrFun ha B
  have hu₀ := congrFun hu A
  have hu₁ := congrFun hu B
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,basis,Pi.single_eq_same,
    Pi.single_eq_of_ne hab,Pi.single_eq_of_ne hab.symm] at ha₀ ha₁ hu₀ hu₁
  simp only [A,B,rank_one_action,Fin.sum_univ_two] at ha₀ ha₁ hu₀ hu₁
  have hp (j) : (1 : ℤ) ≤ d j := by exact_mod_cast hd j
  obtain ⟨hs,ht⟩ := planar_obstruction (hp 0) (hp 1) ha₀ ha₁ hu₀ hu₁
  intro j
  fin_cases j
  · exact_mod_cast hs
  · exact_mod_cast ht

variable {c : ℕ} (d : Fin c → ℕ)

theorem one_content (hc : c = 1) (hb : content d = 1) : parameter d = 1 := by
  subst c
  have h : d 0 = 1 := by simpa [content] using hb
  simp [parameter,h]

theorem two_parameter (hc : c = 2) (h : ∀ j, d j = 1) : parameter d = 2 := by
  simp [parameter,h,hc]

/-- The polynomial Smith criterion of §8, in both directions. -/
theorem polynomial_smith_iff (hc : 0 < c) (hd : ∀ j, 0 < d j) :
    (∀ n, PolynomialSmith (W d n)) ↔ content d = 1 ∧ (c ≠ 2 ∨ ∀ j, d j = 1) := by
  constructor
  · intro h
    refine ⟨primitive_necessary d hc hd h,or_iff_not_imp_left.mpr ?_⟩
    intro he
    have he := not_not.mp he
    subst c
    exact two_necessary d hd (h 1)
  rintro ⟨hb,ht⟩ n
  rw [← system_W d hb]
  apply System.polynomial_smith_young _ (level_ranks _) hc
  · exact fun he => one_content d he hb
  exact fun he => two_parameter d he (ht.resolve_left (not_not.mpr he))

end Critical.Young
