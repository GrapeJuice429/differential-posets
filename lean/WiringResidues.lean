import WiringGram
import MarkedInput

/-! # The integral Gram residue of the common labels -/
namespace TorsionRealization.Wiring
open Finset Graph Round
open scoped Classical
noncomputable section

lemma sum_residues {I : Type} (T : Finset I) {f g : I → ℤ} {m : ℤ}
    (h : ∀ i, f i ≡ g i [ZMOD m]) : (∑ i ∈ T, f i) ≡ (∑ i ∈ T, g i) [ZMOD m] := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

lemma coeff {y N : ℕ} (hy : N^2 ∣ 3*y) (ex : Bool) :
    Supply.contribution y ex ≡ (if ex then 11 else 2) [ZMOD (N:ℤ)^2] := by
  have e : 3*(y:ℤ) ≡ 0 [ZMOD (N:ℤ)^2] := by
    rw [Int.modEq_zero_iff_dvd]
    exact_mod_cast hy
  cases ex
  · change 6*(y:ℤ)+2 ≡ 2 [ZMOD (N:ℤ)^2]
    rw [show 6*(y:ℤ) = 2*(3*y) by ring]
    simpa using (e.mul_left 2).add_right 2
  · change 18*(y:ℤ)+11 ≡ 11 [ZMOD (N:ℤ)^2]
    rw [show 18*(y:ℤ) = 6*(3*y) by ring]
    simpa using (e.mul_left 6).add_right 11

variable {n y t N : ℕ} {S A H ι : Type} [AddCommGroup A] [Fintype A] [Fintype S]
  [AddCommGroup H] {orders : ι → ℕ} {e : H ≃+ ((i : ι) → ZMod (orders i))}
  {M : Matrix ι ι ℤ} (P : Prescription H orders e N M A S)

lemma residue [NeZero n] {b : Batches n t A} (D : Supply P.req b y)
    (hn : Odd n) (hy : N^2 ∣ 3*y) (i j : ι) :
    (∑ v, P.w (D.label v) i * P.w (D.label v) j) ≡ M i j [ZMOD (N:ℤ)^2] := by
  let F (a : A) := P.w a i * P.w a j
  have h := D.total F (by simp [F,P.zero]) (fun s => P.signs s i j) hn
  change (∑ v, F (D.label v)) ≡ M i j [ZMOD (N:ℤ)^2]
  rw [h]
  have zero := ((P.vanish i j).mul_left (t:ℤ)).mul_left (↑(n/2+1 : ℕ) : ℤ)
  rw [mul_zero,mul_zero] at zero
  refine Int.ModEq.trans (zero.add ?_) (by rw [zero_add])
  refine Int.ModEq.trans ?_ (P.residue i j)
  apply sum_residues
  intro s
  dsimp only [F]
  rw [← mul_assoc]
  exact ((coeff hy _).mul_right _).mul_right _

end
end TorsionRealization.Wiring
