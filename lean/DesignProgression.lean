import DesignIngredients
import DesignGDD
import DesignFieldRemove
import DesignFieldPairs

/-!
# Clique decompositions for the whole progression

The finite removal construction and the two finite-field arguments give
three starting designs. The group-divisible construction then makes one
modulus work simultaneously, with arbitrarily many groups. In particular
there is no external dense-decomposition hypothesis in this theorem.
-/
namespace TorsionRealization.Design
open scoped Classical
noncomputable section

lemma factor_groups {d y g : ℕ} (hy : 0 < y) (dv : d*g ∣ y) :
    ∃ m, d ≤ m ∧ y = m*g := by
  obtain ⟨k,rfl⟩ := dv
  have hp : 0 < k := Nat.pos_of_mul_pos_left hy
  exact ⟨d*k,Nat.le_mul_of_pos_right _ hp,by rw [Nat.mul_right_comm]⟩

theorem inputs (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℕ, 0 < L ∧ ∀ y : ℕ, 0 < y → L ∣ y → Input d y := by
  haveI : Nonempty (Patches d) :=
    ⟨⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩,⟨0,by omega⟩,⟨0,by omega⟩⟩⟩
  obtain ⟨A⟩ := grid_absorber d hd
  obtain ⟨M,hM,ug⟩ := gdd d hd
  obtain ⟨g,hg,mg,plain,grid⟩ := field_remove d hd A M hM
  obtain ⟨k,hk,mk,pairs⟩ := field_pairs d hd M hM
  have hd' : 0 < d := by omega
  refine ⟨(d*g)*(d*k), Nat.mul_pos (Nat.mul_pos hd' hg) (Nat.mul_pos hd' hk),?_⟩
  intro y hy dv
  obtain ⟨a,ha,ya⟩ := factor_groups (by omega : 0 < 2*y)
    (dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans dv) _ : d*g ∣ 2*y)
  obtain ⟨b,hb,yb⟩ := factor_groups hy ((dvd_mul_left _ _).trans dv : d*k ∣ y)
  have h₁ : GDD.Uniform d a g := ug a g ha hg mg
  have h₂ : GDD.Uniform d b (k*2) :=
    ug b _ hb (Nat.mul_pos hk (by decide)) (dvd_mul_of_dvd_left mk _)
  refine ⟨?_,?_,scale_grids ?_⟩
  · rw [ya]
    exact scale_plain plain h₁
  · rw [yb]
    exact scale_pairs pairs h₂
  · rw [ya]
    exact scale_holes grid h₁

end
end TorsionRealization.Design
