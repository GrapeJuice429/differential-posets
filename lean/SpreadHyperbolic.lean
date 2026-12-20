import TorsionEncoding
import TorsionSums

/-!
# A vanishing criterion for a hyperbolic marked group

If all weighted sums of the column labels vanish modulo the square of
an annihilator, the dual generators can be chosen to have zero Gram
residues. This applies to the entire parameter-64 table.
-/
namespace TorsionRealization
open Matrix Function
open scoped Classical
noncomputable section
variable {ι H V B : Type} [AddCommGroup H] [Finite H] {d : ι → ℕ}

def hyperbolicLifts (e : H ≃+ CyclicProd d) : Lifts (hyperbolic H) d where
  coords := (hyperbolicMark H).trans e
  y i := (0,(zchar (d i)).comp ((Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom))
  test i h := by
    change zchar (d i) (e h.val.1 i) + h.val.2 0 = _
    rw [map_zero,add_zero]
    rfl

lemma hyperbolic_numerator (e : H ≃+ CyclicProd d) : (hyperbolicLifts e).HasNumerator 0 := by
  intro i j
  change ((hyperbolicLifts e).y i).2 0 + ((hyperbolicLifts e).y j).2 0 = _
  simp

omit [Finite H] in
lemma orders_dvd {N : ℕ} (e : H ≃+ CyclicProd d) (hN : ∀ h : H, N • h = 0) (i : ι) :
    d i ∣ N := by
  let v : CyclicProd d := fun _ => 1
  have h : N • v = 0 := by
    rw [← e.apply_symm_apply v,← map_nsmul,hN,map_zero]
  have k := congrFun h i
  change N • (1 : ZMod (d i)) = 0 at k
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at k
  exact k

theorem hyperbolic_of_uniform [Fintype B] [Fintype V] [DecidableEq V]
    (C : Matrix B V ℤ) (hC : Injective C.mulVecLin) (u : Cok Cᵀ ≃+ H)
    (N : ℕ) (hN : ∀ h : H, N • h = 0)
    (hc : ∀ F : H → ℤ, F 0 = 0 → (∑ v, F (u (cls C v))) ≡ 0 [ZMOD (N:ℤ)^2]) :
    Nonempty (Isometry (gramMarked C hC) (hyperbolic H)) := by
  obtain ⟨ι,_,d,hd,⟨e⟩⟩ := cyclic_coordinates H
  letI : ∀ i, NeZero (d i) := fun i => ⟨(Nat.zero_lt_of_lt (hd i)).ne'⟩
  let w (a : H) (i : ι) : ℤ := (e a i).val
  have hw (v : V) (i : ι) :
      (w (u (cls C v)) i : ZMod (d i)) =
        (hyperbolicLifts e).coords ((u.trans (hyperbolicMark H).symm) (cls C v)) i := by
    change (w _ i : ZMod (d i)) = e (u (cls C v)) i
    simp [w]
  have eq (i j) := hc (fun h => w h i * w h j) (by simp [w])
  exact ⟨(isometry_of_numerator (hyperbolicLifts e) hd (hyperbolic_numerator e)
    C hC (u.trans (hyperbolicMark H).symm) (fun v => w (u (cls C v))) N
    (orders_dvd e hN) hw eq).choose⟩

end
end TorsionRealization
