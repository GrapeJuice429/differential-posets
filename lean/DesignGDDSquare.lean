import DesignGDDTools

/-!
# Interpolating two rows of a symmetric array

The positions are unordered pairs, including the diagonal. Two distinct
rows have exactly one common position, so interpolation on `2*m - 1`
positions is equivalent to prescribing two rows that agree there.
-/

noncomputable section
namespace TorsionRealization.Design.GDD
open Finset
open scoped Classical

variable {m : ℕ} {i j : Fin m} {A : Type}

def slot (i j : Fin m) : Fin m × Fin m := if i ≤ j then (i,j) else (j,i)

theorem slot_comm (i j : Fin m) : slot i j = slot j i := by
  unfold slot
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem slot_eq {u v : Fin m} (h : slot i u = slot j v) :
    i = j ∧ u = v ∨ i = v ∧ u = j := by
  unfold slot at h
  split_ifs at h <;> rw [Prod.mk.injEq] at h <;> omega

theorem slot_injective (i : Fin m) : Function.Injective (slot i) := by
  intro u v h
  have := slot_eq h
  omega

def row (i : Fin m) := univ.image (slot i)

theorem slot_mem (i j : Fin m) : slot i j ∈ row i :=
  mem_image_of_mem _ (mem_univ j)

theorem row_card (i : Fin m) : (row i).card = m :=
  (card_image_of_injective _ (slot_injective i)).trans (Finset.card_fin _)

theorem rows_inter (h : i ≠ j) : row i ∩ row j = {slot i j} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_inter.mpr ⟨slot_mem _ _,by rw [slot_comm]; exact slot_mem _ _⟩,?_⟩
  intro x hx
  obtain ⟨hi,hj⟩ := mem_inter.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,hv⟩ := mem_image.mp hj
  have hu := ((slot_eq hv).resolve_left (fun he => h he.1.symm)).1
  rw [hu]

theorem rows_card (h : i ≠ j) : (row i ∪ row j).card = 2*m-1 := by
  have he := card_union_add_card_inter (row i) (row j)
  rw [rows_inter h,card_singleton,row_card,row_card] at he
  omega

abbrev SquareCode (m : ℕ) (A : Type) := Code (Fin m × Fin m) (2*m-1) A

def Code.readRow (C : SquareCode m A) (x : Fin (2*m-1) → A) (i j : Fin m) :=
  C.run x (slot i j)

theorem Code.pair_rows [Fintype A] (C : SquareCode m A) (h : i ≠ j)
    (u v : Fin m → A) (he : u j = v i) :
    ∃! x, C.readRow x i = u ∧ C.readRow x j = v := by
  let f := Function.extend (slot i) u (Function.extend (slot j) v (fun _ => u i))
  have hf : ∀ k, f (slot i k) = u k := (slot_injective i).extend_apply _ _
  have hg : ∀ k, f (slot j k) = v k := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [slot_comm,hf,he]
    have hn : ¬ ∃ t, slot i t = slot j k := by
      rintro ⟨t,ht⟩
      exact hk (((slot_eq ht).resolve_left (fun h' => h h'.1)).1.symm)
    unfold f
    rw [Function.extend_apply' _ _ _ hn,(slot_injective j).extend_apply]
  obtain ⟨x,hx,hu⟩ := C.interpolate _ (rows_card h) f
  refine ⟨x,⟨funext fun k => (hx _ (mem_union_left _ (slot_mem i k))).trans (hf k),
    funext fun k => (hx _ (mem_union_right _ (slot_mem j k))).trans (hg k)⟩,?_⟩
  rintro y ⟨hy,hz⟩
  apply hu
  intro q hq
  rcases mem_union.mp hq with hq|hq
  · obtain ⟨k,_,rfl⟩ := mem_image.mp hq
    exact (congrFun hy k).trans (hf k).symm
  · obtain ⟨k,_,rfl⟩ := mem_image.mp hq
    exact (congrFun hz k).trans (hg k).symm

end TorsionRealization.Design.GDD
