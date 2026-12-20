import CritPolynomials
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polynomial presentations of integer endomorphisms

The pencil is the actual matrix `X I - T` over the polynomial ring.
Its cokernel is identified by evaluating each component at the endomorphism
on the corresponding integral basis vector.
-/

noncomputable section
namespace Critical
open Module Polynomial
open scoped Classical Matrix

variable {M I J : Type} [AddCommGroup M] [Fintype I] [Fintype J]

/-- The polynomial pencil in an arbitrary integral basis. -/
def pencilMatrix (b : Basis I ℤ M) (T : Module.End ℤ M) : Matrix I I ℤ[X] :=
  (X : ℤ[X]) • (1 : Matrix I I ℤ[X]) - (LinearMap.toMatrix b b T).map C

def pencil (b : Basis I ℤ M) (T : Module.End ℤ M) : Module.End ℤ[X] (I → ℤ[X]) :=
  (pencilMatrix b T).mulVecLin

/-- Smith form over ℤ[X], allowing a common permutation of diagonal positions.
The two maps are genuine invertible polynomial changes of basis. -/
def PolynomialSmith (T : Module.End ℤ M) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : J → ℤ[X]),
    (∀ i j, P i ∣ P j ∨ P j ∣ P i) ∧
    ∀ (I : Type) [Fintype I] (b : Basis I ℤ M),
    ∃ U V : (I → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X]),
      ∀ y j, U (pencil b T y) j = P j * V y j

namespace Pencil
variable (b : Basis I ℤ M) (d : Basis J ℤ M) (T : Module.End ℤ M)

/-- Embed an integral vector as a vector of constant polynomials. -/
def constant : M →ₗ[ℤ] (I → ℤ[X]) where
  toFun x i := C (b.repr x i)
  map_add' := by
    intro x y
    funext i
    simp
  map_smul' := by
    intro a x
    funext i
    simp [zsmul_eq_mul]

omit [Fintype I] in
theorem constant_apply (x : M) (i : I) : constant b x i = C (b.repr x i) := rfl

omit [Fintype I] in
@[simp] theorem constant_basis (i : I) : constant b (b i) = Pi.single i 1 := by
  funext j
  rw [constant_apply,Basis.repr_self_apply,Pi.single_apply]
  split <;> simp_all [eq_comm]

theorem expand (y : I → ℤ[X]) : ∑ i, y i • constant b (b i) = y := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply,mul_ite]

/-- Polynomial-linear extension of an endomorphism in two bases. -/
def extension (T : Module.End ℤ M) : (I → ℤ[X]) →ₗ[ℤ[X]] (J → ℤ[X]) :=
  ((LinearMap.toMatrix b d T).map C).mulVecLin

theorem extension_basis (i : I) : extension b d T (constant b (b i)) = constant d (T (b i)) := by
  rw [extension,constant_basis,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  funext j
  exact congrArg C (LinearMap.toMatrix_apply b d T j i)

theorem extension_const (x : M) : extension b d T (constant b x) = constant d (T x) := by
  rw [← b.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_zsmul,extension_basis,map_smul,map_smul]

theorem extension_inv (y : I → ℤ[X]) :
    extension d b LinearMap.id (extension b d LinearMap.id y) = y := by
  rw [← expand b y,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,extension_basis,extension_const]
  rfl

def changeBasis : (I → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X]) where
  __ := extension b d LinearMap.id
  invFun := extension d b LinearMap.id
  left_inv := extension_inv b d
  right_inv := extension_inv d b

theorem changeBasis_const (x : M) : changeBasis b d (constant b x) = constant d x :=
  extension_const _ _ _ _

theorem pencil_apply (y : I → ℤ[X]) :
    pencil b T y = (X : ℤ[X]) • y - extension b b T y := by
  rw [pencil,pencilMatrix,Matrix.mulVecLin_apply,Matrix.sub_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

theorem pencil_const (x : M) :
    pencil b T (constant b x) = (X : ℤ[X]) • constant b x - constant b (T x) := by
  rw [pencil_apply,extension_const]

theorem pencil_injective : Function.Injective (pencil b T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  rw [pencil_apply,sub_eq_zero] at hy
  by_contra hn
  have hne : (Finset.univ.filter fun i => y i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image _ (fun i => (y i).natDegree) hne
  have he := congrArg (fun p : ℤ[X] => p.coeff ((y i).natDegree+1)) (congrFun hy i)
  change (X * y i).coeff _ =
    (∑ j, C ((LinearMap.toMatrix b b T) i j) * y j).coeff _ at he
  rw [coeff_X_mul,coeff_natDegree,finset_sum_coeff] at he
  apply leadingCoeff_ne_zero.mpr (Finset.mem_filter.mp hi).2
  rw [he]
  apply Finset.sum_eq_zero
  intro j hj
  rw [coeff_C_mul]
  by_cases hz : y j = 0
  · simp [hz]
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hmax j
    (Finset.mem_filter.mpr ⟨hj,hz⟩))),mul_zero]

/-- Evaluate a polynomial vector in its prescribed integral basis. -/
def contract : (I → ℤ[X]) →ₗ[ℤ] M where
  toFun y := ∑ i, aeval T (y i) (b i)
  map_add' := by
    intro y z
    simp only [Pi.add_apply,_root_.map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' := by
    intro a y
    simp only [Pi.smul_apply,map_zsmul,LinearMap.smul_apply,Finset.smul_sum,RingHom.id_apply]

theorem contract_apply (y : I → ℤ[X]) : contract b T y = ∑ i, aeval T (y i) (b i) := rfl

theorem contract_const (x : M) : contract b T (constant b x) = x := by
  simp only [contract_apply,constant_apply,apply_const,Basis.sum_repr]

theorem contract_smul (f : ℤ[X]) (y : I → ℤ[X]) :
    contract b T (f • y) = aeval T f (contract b T y) := by
  simp only [contract_apply,Pi.smul_apply,smul_eq_mul,_root_.map_mul,Module.End.mul_apply,map_sum]

theorem contract_change (y : I → ℤ[X]) : contract d T (changeBasis b d y) = contract b T y := by
  rw [← expand b y,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,contract_smul,changeBasis_const,contract_const,contract_smul,contract_const]

theorem contract_pencil (y : I → ℤ[X]) : contract b T (pencil b T y) = 0 := by
  rw [← expand b y,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,contract_smul,pencil_const,map_sub,contract_smul,contract_const,
    aeval_X,contract_const,sub_self,map_zero]

theorem reduce_term (x : M) (f : ℤ[X]) :
    f • constant b x - constant b (aeval T f x) ∈ LinearMap.range (pencil b T) := by
  induction f using Polynomial.induction_on with
  | C c =>
    have h : C c • constant b x = constant b (c • x) := by
      funext i
      simp [constant_apply]
    rw [apply_const,h,sub_self]
    exact Submodule.zero_mem _
  | add p q hp hq =>
    rw [add_smul,_root_.map_add,LinearMap.add_apply,_root_.map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hp hq
  | monomial n c ih =>
    rw [pow_succ',mul_left_comm,mul_smul,_root_.map_mul,aeval_X,Module.End.mul_apply]
    have h := Submodule.smul_mem (LinearMap.range (pencil b T)) (X : ℤ[X]) ih
    have he := Submodule.add_mem _ h
      (LinearMap.mem_range_self (pencil b T) (constant b (aeval T (C c * X ^ n) x)))
    rw [pencil_const,smul_sub,sub_add_sub_cancel] at he
    exact he

theorem contract_eq_zero (y : I → ℤ[X]) :
    contract b T y = 0 ↔ y ∈ LinearMap.range (pencil b T) := by
  constructor
  · intro h
    have hs : ∑ i, (y i • constant b (b i) - constant b (aeval T (y i) (b i))) ∈
        LinearMap.range (pencil b T) :=
      Submodule.sum_mem _ fun i _ => reduce_term b T (b i) (y i)
    rw [Finset.sum_sub_distrib,expand,← map_sum,← contract_apply,h,map_zero,sub_zero] at hs
    exact hs
  rintro ⟨z,rfl⟩
  exact contract_pencil _ _ _

/-- The diagonal polynomial endomorphism. -/
def diagonal (P : J → ℤ[X]) : Module.End ℤ[X] (J → ℤ[X]) where
  toFun y j := P j * y j
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

omit [Fintype J] in
theorem diagonal_injective {P : J → ℤ[X]} (hp : ∀ j, P j ≠ 0) :
    Function.Injective (diagonal P) := by
  intro y z h
  exact funext fun i => mul_left_cancel₀ (hp i) (congrFun h i)

omit [Fintype J] in
theorem range_diagonal (P : J → ℤ[X]) (y : J → ℤ[X]) :
    y ∈ LinearMap.range (diagonal P) ↔ ∀ j, P j ∣ y j := by
  constructor
  · rintro ⟨x,rfl⟩ j
    exact ⟨x j,rfl⟩
  intro h
  choose x hx using h
  exact ⟨x,(funext hx).symm⟩

/-- An integral change of generators and a diagonal description of the
relations determine both invertible operations on the pencil. -/
theorem smith_of_kernel (P : J → ℤ[X]) (hp : ∀ j, P j ≠ 0)
    (hc : ∀ i j, P i ∣ P j ∨ P j ∣ P i)
    (U : (J → ℤ[X]) ≃ₗ[ℤ[X]] (J → ℤ[X]))
    (hU : ∀ y, contract d T y = 0 ↔ ∀ j, P j ∣ U y j) :
    PolynomialSmith T := by
  refine ⟨J, inferInstance, P, hc, ?_⟩
  intro I _ b
  let L := (changeBasis b d).trans U
  have he : (LinearMap.range (pencil b T)).map L.toLinearMap = LinearMap.range (diagonal P) := by
    ext z
    obtain ⟨y,rfl⟩ := L.surjective z
    have hv : L y ∈ (LinearMap.range (pencil b T)).map L.toLinearMap ↔
        y ∈ LinearMap.range (pencil b T) := by
      refine ⟨?_,fun hy => ⟨y,hy,rfl⟩⟩
      rintro ⟨a,ha,he⟩
      rwa [← L.injective he]
    rw [hv,← contract_eq_zero,
      range_diagonal,← contract_change b d T,hU]
    rfl
  let R := (LinearEquiv.ofInjective (pencil b T) (pencil_injective b T)).trans
    ((L.ofSubmodules _ _ he).trans
      (LinearEquiv.ofInjective (diagonal P) (diagonal_injective hp)).symm)
  refine ⟨L,R,?_⟩
  intro y j
  let z := L.ofSubmodules _ _ he (LinearEquiv.ofInjective _ (pencil_injective b T) y)
  let E := LinearEquiv.ofInjective (diagonal P) (diagonal_injective hp)
  exact congrFun (congrArg Subtype.val (E.apply_symm_apply z).symm) j

end Pencil
end Critical
