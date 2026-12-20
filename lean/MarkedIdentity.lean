import TorsionTransfer
import SmallCounting

/-!
# Identity rows throughout the reflection tail

At every level except the second up map, the constructed orders contain
one unit row per column. For the first up map this uses the private lines
of a general differential prefix.
-/
namespace TorsionRealization
open Matrix Differential Differential.Chain
open scoped Classical
noncomputable section

def UnitRows {I J : Type} [DecidableEq J] (C : Matrix I J ℤ) : Prop :=
  ∀ i, ∃ x, ∀ j, C x j = if i = j then 1 else 0

variable {r : ℕ} {p : ℕ → ℕ} {X : Type*} [PartialOrder X]

lemma units_bottom (o : Ordinary r p X) : UnitRows (upZ o 0) := by
  intro i
  refine ⟨⟨0,by rw [ordinary_points o]; exact o.positive⟩,?_⟩
  intro j
  have e : i = j := Fin.ext (by have := i.isLt; have := j.isLt; have := o.singleton; omega)
  rw [if_pos e]
  apply Int.cast_injective (α := ℚ)
  rw [upZ_cast,ordinary_bottom,Int.cast_one]

lemma units_first (o : Ordinary r p X) : UnitRows (upZ o 1) := by
  intro i
  obtain ⟨x,hx⟩ := (Small.ofPrefix (ordinary_prefix o)).has_private i
  refine ⟨x,?_⟩
  intro j
  have h : upZ o 1 x j = 1 ↔ i = j := by
    rw [← Small.mem_star_iff (ordinary_prefix o),← Small.Diagram.mem_line,hx,
      Finset.mem_singleton,eq_comm]
  by_cases he : i = j
  · rw [if_pos he]
    exact h.mpr he
  rw [if_neg he]
  rcases o.binary 1 x j with k|k
  · rw [← upZ_cast] at k
    exact_mod_cast k
  · rw [← upZ_cast] at k
    exact (he (h.mp (by exact_mod_cast k))).elim

namespace Prefix
variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B]
  [DecidableEq P] [DecidableEq V] [DecidableEq B]
  {D : Matrix V P ℤ} {C : Matrix B V ℤ} (h : Prefix r D C)

private lemma extends_identity (s t : Slice) (hr : 0 < r) (ht : t = Reflection.extend hr s)
    (j : t.Y) : ∃ x : t.X, ∀ y, t.M x y = if j = y then 1 else 0 := by
  subst t
  exact ⟨.inr (⟨0,hr⟩,j),fun _ => rfl⟩

theorem units_tail (n : ℕ) : UnitRows (upZ h.order (n+3)) := by
  intro i
  let e := (label h.stage (n+3)).trans (h.link (n+3)).port
  obtain ⟨x,hx⟩ := extends_identity (h.stage (n+3)) _ h.pos (h.roll n) (e i)
  refine ⟨(label h.stage (n+4)).symm x,?_⟩
  intro j
  apply Int.cast_injective (α := ℚ)
  rw [upZ_cast,h.entries,diagram,Equiv.apply_symm_apply]
  change (h.stage (n+4)).M x (e j) = _
  rw [hx]
  by_cases hi : i = j <;> simp [hi]

theorem units (n : ℕ) (h₂ : n ≠ 2) : UnitRows (upZ h.order n) := by
  match n with
  | 0 => exact units_bottom _
  | 1 => exact units_first _
  | 2 => contradiction
  | n+3 => exact h.units_tail n

end Prefix

/-- The construction chooses the reflection extension in addition to
preserving the indicated labeling and the entire rank function. -/
def Reflected {P V : Type} [Fintype P] [Fintype V] {S : Stars r P V}
    (p : ℕ → ℕ) (L : Layout S) : Prop :=
  ∃ (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
    (a : P ≃ Fin (p 1)) (b : V ≃ Fin (p 2)) (c : L.Top ≃ Fin (p 3)),
    (∀ i j, upZ o 1 (b i) (a j) = S.D i j) ∧
    (∀ i j, upZ o 2 (c i) (b j) = L.C i j) ∧
    (∀ n, p (n+4) = p (n+2) + r * p (n+3)) ∧
    (∀ n, n ≠ 2 → UnitRows (upZ o n))

variable {P V : Type} [Fintype P] [Fintype V] {S : Stars r P V}

theorem Layout.reflected (L : Layout S) : Reflected L.sizes L := by
  let h := L.toPrefix
  refine ⟨Vertex h.diagram,inferInstance,h.order,(label h.stage 1).symm,
    (label h.stage 2).symm,(label h.stage 3).symm,?_,?_,h.ranks_roll,h.units⟩
  · exact upZ_labels h.order (n := 1) _ _ (fun i j => h.unlabel 1 i j)
  · exact upZ_labels h.order (n := 2) _ _ (fun i j => h.unlabel 2 i j)

end
end TorsionRealization
