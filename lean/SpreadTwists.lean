import SpreadSlots
import TorsionElementary

/-!
# Five kernels from at most two swaps

A zero difference represents an untouched column. Choose the first
nonzero label in lexicographic order whose translate is still nonzero.
The two possible swaps use columns 2 and 3, indexing from 0.
-/
namespace TorsionRealization.Table64
open Finset Graph Round Matrix
noncomputable section

def start (a : A) : NZ A :=
  if a = (0,1) then ⟨(1,0),by decide⟩ else ⟨(0,1),by decide⟩

def dest (a : A) : NZ A := ⟨(start a).val + a,
  (by decide : ∀ x : A, (start x).val + x ≠ 0) a⟩

def diff (x y : A) (i : Fin 9) : A :=
  if i = 2 then x else if i = 3 then y else 0

def twist (x y : A) (i : Fin 9) : Equiv.Perm (NZ A) :=
  Equiv.swap (start (diff x y i)) (dest (diff x y i))

theorem still (x y : A) (i : Fin 9) (h : diff x y i = 0) :
    twist x y i = Equiv.refl _ := by
  have he : dest 0 = start 0 := Subtype.ext (add_zero _)
  rw [twist,h,he,Equiv.swap_self]

variable {H : Type} [AddCommGroup H] {π : A →+ H} {x y : A}

structure Generated (π : A →+ H) (x y : A) : Prop where
  left : π x = 0
  right : π y = 0
  span : ∀ k, π k = 0 → ∃ m n : Fin 4, k = m.val • x + n.val • y

lemma Generated.kernel (h : Generated π x y) :
    π.ker = AddSubgroup.closure ({x,y} : Set A) := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).mpr ?_)
  · intro k hk
    obtain ⟨m,n,rfl⟩ := h.span k hk
    apply AddSubgroup.add_mem
    · exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _
    · exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _
  · rintro k (rfl|hk)
    · exact h.left
    have : k = y := hk
    rw [this]
    exact h.right

def switch (h : Generated π x y) : Switch π 9 where
  perm := twist x y
  reserve i hi := still _ _ _ (by
    have e : i ≠ 2 := by intro e; subst i; contradiction
    have f : i ≠ 3 := by intro f; subst i; contradiction
    simp [diff,e,f])
  proj i a := by
    have hz : π (diff x y i) = 0 := by unfold diff; split_ifs <;> simp [h.left,h.right]
    have eq : π (dest (diff x y i)) = π (start (diff x y i)) := by
      rw [dest, map_add, hz, add_zero]
    rw [twist, Equiv.swap_apply_def]
    split_ifs with ha hb
    · rw [ha,eq]
    · rw [hb,eq]
    · rfl
  kill := by
    intro G _ g hg k hk
    have kills (i : Fin 9) : g (diff x y i) = 0 := by
      have e := hg i (start (diff x y i))
      rw [twist,Equiv.swap_apply_left,dest,map_add] at e
      exact add_left_cancel (e.trans (add_zero _).symm)
    obtain ⟨m,n,rfl⟩ := h.span k hk
    have a : g x = 0 := kills 2
    have b' : g y = 0 := kills 3
    rw [map_add,map_nsmul,map_nsmul,a,b',smul_zero,smul_zero,add_zero]

def reduce : A →+ ZMod 2 × ZMod 2 :=
  (squareReduction 2).prodMap (AddMonoidHom.id _)

theorem reduce_onto : Function.Surjective reduce := by
  rintro ⟨a,b'⟩
  obtain ⟨c,rfl⟩ := squareReduction_surjective 2 a
  exact ⟨(c,b'),rfl⟩

theorem no_kernel : Generated (AddMonoidHom.id A) 0 0 :=
  ⟨rfl,rfl,by intro k h; exact ⟨0,0,by simpa using h⟩⟩

theorem vertical : Generated (AddMonoidHom.fst (ZMod 4) (ZMod 2)) (0,1) 0 :=
  ⟨rfl,rfl,by decide⟩

theorem horizontal : Generated (AddMonoidHom.snd (ZMod 4) (ZMod 2)) (1,0) 0 :=
  ⟨rfl,rfl,by decide⟩

theorem middle : Generated reduce (2,0) 0 :=
  ⟨by decide,rfl,by decide⟩

theorem total_kernel : Generated (0 : A →+ ZMod 1) (1,0) (0,1) :=
  ⟨rfl,rfl,by decide⟩

end
end TorsionRealization.Table64
