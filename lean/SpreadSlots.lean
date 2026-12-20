import SpreadNetwork

/-!
# The permutation on the distinguished star

Record the individual transpositions at their actual slots. A color
belongs to a unique batch and column. Its incident edge at infinity is
also unique. Outside the occupied slots everything is fixed.
-/
namespace TorsionRealization.Table64
open Finset Graph Round Matrix
open scoped Classical
noncomputable section

abbrev Slot := NZ A × Fin 9
def slot (z : Slot) : V := edge none ((atPoint odd none).symm (b.code z)).val

lemma slot_inj : Function.Injective slot := by
  intro i j h
  exact b.inj ((atPoint odd none).symm.injective (Subtype.ext (edge_inj _ h)))

lemma slot_val (f : ZMod 63 → A) (z : Slot) : paint f (slot z) = f (b.code z) := by
  rw [slot,paint_edge f ((atPoint odd none).symm _).2.symm]
  exact congrArg f ((atPoint odd none).apply_symm_apply _)

lemma slot_tag (z : Slot) : tag (slot z) = z.1 := by rw [tag, slot_val, b.base_on]

lemma slot_or_zero (v : V) (h : v ∈ fan (none : P)) (hv : v ∉ Set.range slot) :
    tag v = 0 := by
  simp only [fan,mem_insert,mem_image] at h
  rcases h with rfl|h
  · exact paint_tip _ _
  obtain ⟨q,_,rfl⟩ := h
  by_cases hq : q = none
  · rw [hq,tag,paint_loop]
  rw [tag,paint_edge _ (Ne.symm hq),Batches.base]
  apply b.unused
  rintro ⟨z,hz⟩
  apply hv
  refine ⟨z,?_⟩
  rw [slot,hz]
  exact congrArg (edge none) (congrArg Subtype.val ((atPoint odd none).symm_apply_apply ⟨q,hq⟩))

variable {H : Type} [AddCommGroup H] {π : A →+ H}

def exchange (s : Switch π 9) : Equiv.Perm Slot where
  toFun z := ((s.perm z.2).symm z.1,z.2)
  invFun z := (s.perm z.2 z.1,z.2)
  left_inv z := by simp
  right_inv z := by simp

def change (s : Switch π 9) : Equiv.Perm V :=
  let e := Equiv.ofInjective slot slot_inj
  Equiv.Perm.ofSubtype ((e.symm.trans (exchange s)).trans e)

lemma change_slot (s : Switch π 9) (z : Slot) :
    change s (slot z) = slot ((s.perm z.2).symm z.1,z.2) := by
  let e := Equiv.ofInjective slot slot_inj
  rw [change,Equiv.Perm.ofSubtype_apply_of_mem _ (show slot z ∈ Set.range slot from ⟨z,rfl⟩)]
  change (e (exchange s (e.symm (e z)))).val = _
  rw [e.symm_apply_apply]
  rfl

lemma change_fix (s : Switch π 9) (v : V) (h : v ∉ Set.range slot) : change s v = v :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ h

def move (s : Switch π 9) : Move (fan (none : P)) tag ((b.net s).a none) where
  perm := change s
  off v hv := change_fix s v (by rintro ⟨z,rfl⟩; exact hv (by simp [slot]))
  fixed v _ hz := change_fix s v (by
    rintro ⟨z,rfl⟩
    exact z.1.2 ((slot_tag z).symm.trans hz))
  act v hv := by
    by_cases h : v ∈ Set.range slot
    · obtain ⟨z,rfl⟩ := h
      rw [change_slot,slot_tag]
      change paint (b.dye s none) (slot ((s.perm z.2).symm z.1,z.2)) = z.1.val
      rw [slot_val,Batches.dye,if_pos rfl,b.on_code]
      simp
    rw [change_fix _ _ h,slot_or_zero _ hv h]
    exact (b.held s none v).mpr (slot_or_zero _ hv h)

variable {L : Layout plane}

theorem select (h : Base L) (onto : Function.Surjective π) (s : Switch π 9) :
    ∃ M : Layout plane, OneStar none L M ∧
      M.family none = rename (change s) (L.family none) ∧
      ∃ u : Cok M.Cᵀ ≃+ H, ∀ v, u (cls M.C v) = π (tag v) := by
  let w := move s
  let M : Layout plane := L.changeAt (p := none) w (h none)
  have one : OneStar none L M := L.one w (h none)
  refine ⟨M,one,if_pos rfl,?_⟩
  have fresh (p : P) : Core.Local 64 (fan p) ((b.net s).a p) (M.family p) := by
    by_cases hp : p = none
    · subst p
      change Core.Local _ _ _ (L.atOne w none)
      rw [Layout.atOne,if_pos rfl]
      exact w.move (h none)
    change Core.Local _ _ (paint (b.dye s p)) _
    rw [one.same _ hp,Batches.dye,if_neg hp]
    exact h p
  have eq : M = (b.net s).layout fresh := rfl
  rw [eq]
  exact b.identify s odd onto fresh

end
end TorsionRealization.Table64
