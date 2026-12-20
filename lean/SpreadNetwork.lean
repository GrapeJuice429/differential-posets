import SpreadSizes
import SpreadHyperbolic
import BlocksSums
import MarkedCarries

/-!
# Shared prefix of the five parameter-64 cases

Every nonzero label occurs 288 times on edges. This is divisible by 16,
so any quotient has a hyperbolic marked pairing. We retain the full
lower incidence information and the original size of each star.
-/
namespace TorsionRealization.Table64
open Finset Graph Round Matrix
open scoped Classical
noncomputable section

def b : Batches 63 9 A := Batches.consecutive (by decide) (by rw [card_A])
def tag : V → A := paint b.base
lemma odd : Odd 63 := by decide

lemma count (p : P) (a : A) (ha : a ≠ 0) :
    hits (fun v : fan p => tag v = a) = 9 :=
  (painted b.base odd p a ha).trans (b.multiplicity _ a ha)

lemma sum_all (F : A → ℤ) (hz : F 0 = 0) : (∑ v, F (tag v)) = 288 * ∑ a, F a := by
  have h := Wiring.both_ends (P := P) (fun v => F (tag v))
    (fun p => by simp [tag,hz]) (fun p => by simp [tag,hz])
  have each (p : P) : (∑ v ∈ fan p, F (tag v)) = (9:ℤ) * ∑ a, F a := by
    rw [← sum_coe_sort (fan p) (fun v => F (tag v))]
    exact Wiring.uniform (fun v : fan p => tag v) F hz 9 (count p)
  simp_rw [each] at h
  rw [sum_const,card_univ,point_count,nsmul_eq_mul] at h
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [← h]
  push_cast
  ring

def Sizes (L : Layout plane) : Prop :=
  L.sizes 0 = 1 ∧ L.sizes 1 = 64 ∧ L.sizes 2 = 2144 ∧ L.sizes 3 = 53760

def Base (L : Layout plane) : Prop :=
  ∀ p, Core.Local 64 (fan p) tag (L.family p)

theorem original : ∃ L : Layout plane, Base L ∧ Sizes L := by
  choose F hF card out using fun p : P => star (S := fan p) (a := tag)
    (by rw [size,point_count]) (count p)
  let N := b.net (unchanged A 9)
  have use : ∀ p, Core.Local 64 (fan p) (N.a p) (F p) := by
    intro p
    have e : N.a p = tag := by
      change paint (b.dye (unchanged A 9) p) = _
      unfold Batches.dye
      split <;> rfl
    rw [e]
    exact hF p
  let L := N.layout use
  refine ⟨L,hF,sizes L tag count card ?_⟩
  intro p v hv
  change reps (F p) v = _
  split
  · exact out _ _ hv (by assumption)
  · rename_i h
    have hh := (hF p).sat v hv h
    omega

variable {H : Type} [AddCommGroup H] {π : A →+ H} {L : Layout plane}

theorem killed (onto : Function.Surjective π) (h : H) : (4:ℕ) • h = 0 := by
  obtain ⟨a,rfl⟩ := onto h
  rw [← map_nsmul,show (4:ℕ) • a = 0 by
    exact (by decide : ∀ x : A, (4:ℕ) • x = 0) a,map_zero]

theorem paired [Finite H] (onto : Function.Surjective π)
    (u : Cok L.Cᵀ ≃+ H) (hu : ∀ v, u (cls L.C v) = π (tag v)) :
    Nonempty (Isometry (gramMarked L.C L.injective) (hyperbolic H)) := by
  apply hyperbolic_of_uniform L.C L.injective u 4 (killed onto)
  intro F hz
  simp_rw [hu]
  rw [sum_all (fun a => F (π a)) (by simp [hz]),Int.modEq_zero_iff_dvd]
  exact dvd_mul_of_dvd_left (by decide) _

end
end TorsionRealization.Table64
