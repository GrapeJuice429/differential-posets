import TowerObstruction
import TowerWeights
import TowerBoundary

/-! # Low-rank necessary conditions for weighted Young products -/

noncomputable section
namespace Critical.Young
open Polynomial YoungDiagram Gaetz
open scoped Classical

variable {c n : ℕ} (d : Fin c → ℕ)

theorem rank_zero_weight (j : Fin c) :
    weight d (emptyTuple c).val (coloredBox j).val = d j := by
  apply Int.cast_injective (α := ℂ)
  rw [weight_cast,first_edge,Int.cast_natCast]

theorem rank_one_action (x : Level c 1) (j : Fin c) :
    W d 1 x (coloredBox j) = d j * ∑ l, (d l : ℤ) * x (coloredBox l) := by
  change (∑ A : DiagramsAt c 0, weight d A.val (coloredBox j).val *
    ∑ B : DiagramsAt c 1, weight d A.val B.val * x B) = _
  rw [Finset.sum_eq_single_of_mem (emptyTuple c) (Finset.mem_univ _) (fun A _ h =>
    (h (empty_unique _)).elim),rank_zero_weight]
  congr 1
  let e := Equiv.ofBijective coloredBox (coloredBox_bijective c)
  rw [← e.sum_comp (fun B => weight d (emptyTuple c).val B.val * x B)]
  apply Finset.sum_congr rfl
  intro l _
  change weight d (emptyTuple c).val (coloredBox l).val * _ = _
  rw [rank_zero_weight]
  rfl

theorem rank_one_basis (i j : Fin c) :
    W d 1 (basis (coloredBox i)) (coloredBox j) = (d j : ℤ) * d i := by
  rw [rank_one_action,Finset.sum_eq_single i]
  · rw [basis,Pi.single_eq_same,mul_one]
  · intro l _ h
    rw [basis,Pi.single_eq_of_ne (fun he => h ((coloredBox_bijective c).1 he)),mul_zero]
  simp

theorem rank_one_square (x : Level c 1) :
    W d 1 (W d 1 x) = (parameter d : ℤ) • W d 1 x := by
  funext A
  obtain ⟨j,rfl⟩ := (coloredBox_bijective _).surjective A
  simp only [rank_one_action,Pi.smul_apply,smul_eq_mul,parameter,Nat.cast_sum,Nat.cast_pow]
  simp_rw [← mul_assoc,← pow_two]
  rw [← Finset.sum_mul]
  ring

theorem second_weight (w : Fin 1 → ℕ) (A : DiagramsAt 1 2) :
    weight w (coloredBox 0).val A.val = w 0 := by
  apply weight_edge
  constructor
  · intro l hl
    exact (hl (Subsingleton.elim _ _)).elim
  simp only [coloredBox,if_true]
  constructor
  · apply cells_subset_iff.mp
    intro z hz
    rw [show z = (0,0) from Finset.mem_singleton.mp hz]
    exact single_nonempty (by decide) A
  rw [single_size]
  simp [oneBox]

theorem second_matrix (w : Fin 1 → ℕ) (A B : DiagramsAt 1 2) :
    W w 2 (basis B) A = (w 0 : ℤ) * w 0 := by
  change (∑ C : DiagramsAt 1 1, weight w C.val A.val * down w 1 (basis B) C) = _
  rw [Finset.sum_eq_single_of_mem (coloredBox 0) (Finset.mem_univ _),
    down_basis,second_weight,second_weight]
  intro C _ hc
  obtain ⟨j,rfl⟩ := (coloredBox_bijective _).surjective C
  exact (hc (congrArg _ (Subsingleton.elim j 0))).elim

theorem primitive_of_offdiag {A B : DiagramsAt c n} (h : PolynomialSmith (W d n))
    (hab : A ≠ B) (hne : W d n (basis A) B ≠ 0) : content d = 1 := by
  let b := Pi.basisFun ℤ (DiagramsAt c n)
  have he : b.repr (W d n (b A)) B ≠ 0 := by
    simpa only [b,Pi.basisFun_repr,Pi.basisFun_apply,basis] using hne
  have hc := Pencil.content_obstruction h hab he (content d : ℤ) (by
    intro x l
    rw [W_reduced]
    simp only [b,Pi.basisFun_repr,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast hc)

theorem primitive_necessary (hc : 0 < c) (hd : ∀ j, 0 < d j)
    (h : ∀ n, PolynomialSmith (W d n)) : content d = 1 := by
  by_cases h₁ : c = 1
  · subst c
    obtain ⟨A,B,hab⟩ := Fintype.one_lt_card_iff.mp
      (show 1 < Fintype.card (DiagramsAt 1 2) by change 1 < ranks 1 2; simp)
    apply primitive_of_offdiag _ (h 2) hab
    rw [second_matrix]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (hd _).ne') (Nat.cast_ne_zero.mpr (hd _).ne')
  let i : Fin c := ⟨0,hc⟩
  let j : Fin c := ⟨1,by omega⟩
  have hij : coloredBox i ≠ coloredBox j :=
    fun e => Nat.zero_ne_one (congrArg Fin.val ((coloredBox_bijective _).1 e))
  apply primitive_of_offdiag _ (h 1) hij
  rw [rank_one_basis]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (hd _).ne') (Nat.cast_ne_zero.mpr (hd _).ne')

theorem reduce_rank_one (x : Level c 1) (f : ℤ[X]) :
    ∃ a b : ℤ, aeval (W d 1) f x = a • x + b • W d 1 x := by
  induction f using Polynomial.induction_on with
  | C c => exact ⟨c,0,by rw [apply_const,zero_smul,add_zero]⟩
  | add p q hp hq =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨u,v,h'⟩ := hq
    refine ⟨a+u,b+v,?_⟩
    rw [_root_.map_add,LinearMap.add_apply,h,h',add_smul,add_smul,add_add_add_comm]
  | monomial n c ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨0,a + b * parameter d,?_⟩
    rw [pow_succ',mul_left_comm,_root_.map_mul,aeval_X,Module.End.mul_apply,h,
      _root_.map_add,map_smul,map_smul,rank_one_square,zero_smul,zero_add,add_smul,mul_smul]

end Critical.Young
