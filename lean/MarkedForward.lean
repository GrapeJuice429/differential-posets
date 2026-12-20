import MarkedElementary
import MarkedActual
/- From the transpose formulation, derive a forward
   basis diagonalization of every forward matrix, including all zero rows. -/
namespace TorsionRealization.Direct
open TorsionRealization Matrix Function
noncomputable section

section Adjoints
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
lemma expandDot (f : (J → ℤ) ≃ₗ[ℤ] (I → ℤ)) (x : I → ℤ) (y : J → ℤ) :
    (fun j => x ⬝ᵥ f (Pi.single j 1)) ⬝ᵥ y = x ⬝ᵥ f y := by
  have e : ∑ j, y j • (Pi.single j (1 : ℤ) : J → ℤ) = y := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← e,map_sum,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,dotProduct_smul,smul_eq_mul,mul_comm]

def contra (f : (I → ℤ) ≃ₗ[ℤ] (J → ℤ)) : (I → ℤ) ≃ₗ[ℤ] (J → ℤ) where
  toFun x j := x ⬝ᵥ f.symm (Pi.single j 1)
  invFun y i := y ⬝ᵥ f (Pi.single i 1)
  left_inv x := funext fun i => by dsimp only; rw [expandDot,f.symm_apply_apply,dotProduct_single_one]
  right_inv y := funext fun j => by dsimp only; rw [expandDot,f.apply_symm_apply,dotProduct_single_one]
  map_add' _ _ := funext fun _ => add_dotProduct _ _ _
  map_smul' _ _ := funext fun _ => smul_dotProduct _ _ _

def factors (I J : Type) :
    ((I ⊕ J) → ℤ) ≃ₗ[ℤ] (I → ℤ) × (J → ℤ) where
  toFun z := (z ∘ Sum.inl,z ∘ Sum.inr)
  invFun z := Sum.elim z.1 z.2
  left_inv _ := by ext (_|_) <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Adjoints

variable {m n : ℕ} {C : Matrix (Fin m) (Fin n) ℤ} {d : Fin n → ℕ}

def forwardSmith (C : Matrix (Fin m) (Fin n) ℤ) (d : Fin n → ℕ) : Prop :=
  (∀ i j, i ≤ j → d i ∣ d j) ∧
  ∃ (u : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (v : (Fin m → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) × (Fin (m-n) → ℤ)),
    ∀ x, v (C.mulVecLin x) = ((fun i => (d i : ℤ) * u x i),0)

theorem forward (h : UpSmith C d) (hm : n ≤ m) : forwardSmith C d := by
  obtain ⟨e,f,ef⟩ := h.bases hm
  let w := factors (Fin n) (Fin (m-n))
  let g := f.trans w.symm
  refine ⟨h.chain,contra e,(contra g).trans w,?_⟩
  intro x
  have proj (t : Fin n ⊕ Fin (m-n)) (j : Fin n) :
      e (Cᵀ.mulVecLin (g.symm (Pi.single t 1))) j =
        (d j : ℤ) * ((Pi.single t 1 : Fin n ⊕ Fin (m-n) → ℤ) (Sum.inl j)) := by
    rw [ef]
    change (d j : ℤ) * (f (f.symm (w (Pi.single t 1)))).1 j = _
    rw [f.apply_symm_apply]
    rfl
  have eval (t : Fin n ⊕ Fin (m-n)) :
      contra g (C.mulVecLin x) t = x ⬝ᵥ Cᵀ.mulVecLin (g.symm (Pi.single t 1)) := by
    change (C *ᵥ x) ⬝ᵥ g.symm (Pi.single t 1) = _
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose, dotProduct_comm]
    rfl
  apply Prod.ext
  · funext i
    have ei : Cᵀ.mulVecLin (g.symm (Pi.single (Sum.inl i) 1)) =
        (d i : ℤ) • e.symm (Pi.single i 1) := by
      apply e.injective
      rw [map_smul,e.apply_symm_apply]
      funext j
      rw [proj]
      by_cases hj : j = i <;> simp [Pi.single_apply,hj]
    change contra g (C.mulVecLin x) (.inl i) = _
    rw [eval,ei,dotProduct_smul]
    rfl
  · funext i
    have ei : Cᵀ.mulVecLin (g.symm (Pi.single (Sum.inr i) 1)) = 0 := by
      apply e.injective
      funext j
      rw [proj]; simp
    change contra g (C.mulVecLin x) (.inr i) = 0
    rw [eval,ei,dotProduct_zero]

theorem positiveSmith (h : forwardSmith C d) (hc : Injective C.mulVecLin) (i : Fin n) :
    0 < d i := by
  obtain ⟨_,e,f,he⟩ := h
  obtain ⟨x,hx⟩ := e.surjective (Pi.single i 1)
  by_contra! hh
  have hz : d i = 0 := by omega
  have zero : C.mulVecLin x = 0 := by
    apply f.injective
    rw [he,map_zero,hx]
    refine Prod.ext ?_ rfl
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply,h,hz]
  have x0 := hc (zero.trans (map_zero _).symm)
  have v := congrFun hx i
  simp [x0] at v

theorem unit_inj (h : UnitRows C) : Injective C.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i
  obtain ⟨u,hu⟩ := h i
  simpa [mulVec,dotProduct,hu] using congrFun hx u

theorem smith_all {r : ℕ} {a : ℕ → ℕ} (q : ExampleOrder r a)
    {s : (n : ℕ) → Fin (a n) → ℕ} (h : SameSmith q.o s) (n : ℕ) :
    (∀ i, 0 < s n i) ∧ forwardSmith (incidenceZ q.o n) (s n) := by
  have d := forward (h n) (by have := q.o.gap_floor n; omega)
  refine ⟨positiveSmith d ?_,d⟩
  by_cases hn : n = 2
  · subst n
    exact (ordinary_prefix q.o).injective
  · exact unit_inj (q.units n hn)

end
end TorsionRealization.Direct
