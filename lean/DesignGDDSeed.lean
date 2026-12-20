import DesignGDDOccurrences

/-!
# A group-divisible design with any fixed number of groups

The fibre of each group is a vector of `m` alphabet symbols. A pair of
vectors first determines its occurrence from the difference in the shared
position, then determines the unique interpolating array. The resulting
design is expanded by an independent transversal design.
-/

noncomputable section
namespace TorsionRealization.Design.GDD
open Finset
open scoped Classical

variable {m d t : ℕ} {i j : Fin m} {A : Type} [Fintype A] [AddCommGroup A]

abbrev Input (m d t : ℕ) (A : Type) := Occurrence m d t × (Fin (2*m-1) → A)

def shifted (C : SquareCode m A) (hd : 2 ≤ d) (hA : Fintype.card A = (m-2).choose (d-2) * t)
    (z : Input m d t A) (i : Fin m) : Fin m → A :=
  C.readRow z.2 i + offset hd hA z.1 i

theorem shifted_difference (C : SquareCode m A) (hd : 2 ≤ d)
    (hA : Fintype.card A = (m-2).choose (d-2) * t) (z : Input m d t A) (i j : Fin m) :
    shifted C hd hA z i j - shifted C hd hA z j i =
      offset hd hA z.1 i j - offset hd hA z.1 j i := by
  simp only [shifted,Pi.add_apply,Code.readRow,slot_comm i j,add_sub_add_left_eq_sub]

theorem shifted_pair_lt (C : SquareCode m A) (hd : 2 ≤ d)
    (hA : Fintype.card A = (m-2).choose (d-2) * t) (h : i < j) (u v : Fin m → A) :
    ∃! z : Input m d t A, i ∈ support z.1 ∧ j ∈ support z.1 ∧
      shifted C hd hA z i = u ∧ shifted C hd hA z j = v := by
  obtain ⟨o,⟨hi,hj,he⟩,ho⟩ := occurrence_of_difference hd hA h (u j - v i)
  have hu : (u - offset hd hA o i) j = (v - offset hd hA o j) i := by
    rw [Pi.sub_apply,Pi.sub_apply]
    rw [← sub_eq_zero]
    calc
      _ = (u j - v i) - (offset hd hA o i j - offset hd hA o j i) := by abel
      _ = 0 := by rw [he,sub_self]
  have hv := C.pair_rows h.ne _ _ hu
  simp_rw [eq_sub_iff_add_eq] at hv
  obtain ⟨x,hx,hx'⟩ := hv
  refine ⟨(o,x),⟨hi,hj,hx⟩,?_⟩
  rintro ⟨p,y⟩ ⟨hpi,hpj,hy,hy'⟩
  have he' := shifted_difference C hd hA (p,y) i j
  rw [hy,hy'] at he'
  have hp : p = o := ho p ⟨hpi,hpj,he'.symm⟩
  subst p
  exact Prod.ext rfl (hx' y ⟨hy,hy'⟩)

theorem shifted_pair (C : SquareCode m A) (hd : 2 ≤ d)
    (hA : Fintype.card A = (m-2).choose (d-2) * t) (h : i ≠ j) (u v : Fin m → A) :
    ∃! z : Input m d t A, i ∈ support z.1 ∧ j ∈ support z.1 ∧
      shifted C hd hA z i = u ∧ shifted C hd hA z j = v := by
  rcases lt_or_gt_of_ne h with h|h
  · exact shifted_pair_lt C hd hA h u v
  obtain ⟨z,⟨hj,hi,hv,hu⟩,hz⟩ := shifted_pair_lt C hd hA h v u
  exact ⟨z,⟨hi,hj,hu,hv⟩,fun y ⟨a,b,c,d⟩ => hz y ⟨b,a,d,c⟩⟩

theorem seed_of_code (C : SquareCode m A) (hd : 2 ≤ d)
    (hA : Fintype.card A = (m-2).choose (d-2) * t) :
    Uniform d m (Fintype.card A ^ m) := by
  apply of_card (Fintype.card_fin m) (show Fintype.card (Fin m → A) = Fintype.card A ^ m by simp)
  exact arrays (fun z : Input m d t A => support z.1) (shifted C hd hA)
    (fun _ => support_card _) (fun _ _ h => shifted_pair C hd hA h)

theorem seed (hd : 2 ≤ d) (hm : d ≤ m) : ∃ g : ℕ, 0 < g ∧ Uniform d m g := by
  let t := factor (m*m)
  let q := (m-2).choose (d-2) * t
  have hq : 0 < q := Nat.mul_pos (Nat.choose_pos (by omega)) (factor_pos _)
  have hl : factor (Fintype.card (Fin m × Fin m)) ∣ q := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact dvd_mul_left _ _
  obtain ⟨A,f,a,ha,⟨C⟩⟩ := alphabet _ (2*m-1) hq hl
  exact ⟨_,Nat.pow_pos (ha.symm ▸ hq : 0 < Fintype.card A),seed_of_code C hd ha⟩

theorem fixed_groups (hd : 2 ≤ d) (hm : d ≤ m) :
    ∃ M : ℕ, 0 < M ∧ ∀ g : ℕ, 0 < g → M ∣ g → Uniform d m g := by
  obtain ⟨g,hg,h⟩ := seed hd hm
  refine ⟨g * factor d,Nat.mul_pos hg (factor_pos _),?_⟩
  rintro n hn ⟨t,rfl⟩
  rw [mul_assoc] at hn ⊢
  exact h.mul (transversal d (Nat.pos_of_mul_pos_left hn) (dvd_mul_right _ _))

end TorsionRealization.Design.GDD
