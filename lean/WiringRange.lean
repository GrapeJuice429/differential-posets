import DesignSixAll

/-!
# The parameter range of §5.2

The design threshold depends only on d. Allow for the fixed number s
of special points and for the core label group of order h. There is
no additional design divisor in the final least common multiple.
-/
namespace TorsionRealization.Wiring
noncomputable section

def modulus (h d N : ℕ) := Nat.lcm (6*h) (Nat.lcm (12*d^2) (2*d*N^2))

lemma modulus_pos {h d N : ℕ} (hh : 0 < h) (hd : 0 < d) (hN : 0 < N) :
    0 < modulus h d N := Nat.lcm_pos (by positivity) (Nat.lcm_pos (by positivity) (by positivity))

lemma room {h s d y u m : ℕ} (hh : 3 ≤ h) (hd : 8 ≤ d) (hs : Even s)
    (hy : 3*y = (d-1)*u) (hu : h+s+4 ≤ u) (hm : h+s+4 ≤ m)
    (eq : 2*d*u = h * (6*m)) :
    ∃ n : ℕ, Odd n ∧ n+1+s = 2*d*u ∧ 2 * (3*y+2) ≤ n+1 ∧
      h + 1 + s ≤ 6*m+1 ∧ (h-1) * (6*m+1) ≤ n := by
  have dy : 2*d*u = 6*y + 2*u := by
    have h₁ : (d-1)*u = d*u-u := by rw [Nat.sub_mul,Nat.one_mul]
    have h₂ : u ≤ d*u := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_assoc]
    omega
  have ht : h * (6*m+1) = 2*d*u + h := by rw [Nat.mul_succ,eq]
  rw [Nat.even_iff] at hs
  refine ⟨2*d*u - (s+1),?_⟩
  rw [Nat.odd_iff,Nat.sub_mul,Nat.one_mul]
  omega

theorem prescribed_range (h s d N : ℕ) (hh : 3 ≤ h) (hd : 8 ≤ d) :
    ∃ B : ℕ, ∀ r : ℕ, B ≤ r → modulus h d N ∣ r →
      ∃ m u y : ℕ, r = 2*d*u ∧ r = h*(6*m) ∧ h+s+4 ≤ u ∧ h+s+4 ≤ m ∧
        3*y = (d-1)*u ∧ N^2 ∣ 3*y ∧ Design.SixInput d y := by
  obtain ⟨C,good⟩ := Design.six_all_large d (by omega)
  have dp : 0 < d := by omega
  have hp : 0 < h := by omega
  refine ⟨6*h*(h+s+4) + 12*d^2*(C+h+s+4),?_⟩
  intro r hr dv
  obtain ⟨m,hm⟩ := Nat.dvd_trans (Nat.dvd_lcm_left _ _) dv
  have dv' := Nat.dvd_trans (Nat.dvd_lcm_right _ _) dv
  obtain ⟨v,hv⟩ := Nat.dvd_trans (Nat.dvd_lcm_left _ _) dv'
  have hm' : h+s+4 ≤ m := Nat.le_of_mul_le_mul_left
    (by omega : 6*h*(h+s+4) ≤ 6*h*m) (by positivity)
  have hv' : C+h+s+4 ≤ v := Nat.le_of_mul_le_mul_left
    (by omega : 12*d^2*(C+h+s+4) ≤ 12*d^2*v) (by positivity)
  let u := 6*d*v
  let y := 2*d*(d-1)*v
  have hu : r = 2*d*u := by rw [hv]; unfold u; ring
  have h₁ : v ≤ u := Nat.le_mul_of_pos_left _ (by positivity)
  have h₂ : v ≤ y := Nat.le_mul_of_pos_left _ (by
    have k : 0 < d-1 := by omega
    positivity)
  have dy : 3*y = (d-1)*u := by unfold u y; ring
  have dk : 2*d*N^2 ∣ r := Nat.dvd_trans (Nat.dvd_lcm_right _ _) dv'
  rw [hu] at dk
  have dvu : N^2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2*d) dk
  refine ⟨m,u,y,hu,by rw [hm]; ring,by omega,hm',dy,?_,good y (by omega) (dvd_mul_right _ _)⟩
  rw [dy]
  exact dvd_mul_of_dvd_right dvu _

end
end TorsionRealization.Wiring
