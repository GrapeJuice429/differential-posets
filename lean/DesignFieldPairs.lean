import DesignFieldEdges
import DesignFieldPrime

/-!
# A clique decomposition of the complete graph minus a perfect matching

For each d-clique take all binary strings and a spare bit. At the
second endpoint of an oriented edge replace the recorded bit by the
spare bit. The bit difference recovers the missing digit. Thus every
combination of color and bit difference occurs exactly once.
-/

noncomputable section
namespace TorsionRealization.Design
open Finset Palette
open scoped Classical

namespace Binary
variable (d : ℕ)
abbrev E := Palette.Edge (fun i j : Fin d => i ≠ j)
abbrev Spins := Fin d → ZMod 2
abbrev Tags := E d × Spins d
abbrev Seeds := Spins d × ZMod 2

def aux (s : Seeds d) := s.1

def color (s : Seeds d) (e : E d) : Tags d :=
  (e,Function.update s.1 e.val.2 s.2)

def decode (x : Tags d × ZMod 2) : Seeds d × E d :=
  ((Function.update x.1.2 x.1.1.val.2 (x.1.2 x.1.1.val.1 - x.2), x.1.2 x.1.1.val.2),
    x.1.1)

theorem keys_bijective : Function.Bijective (keys (aux d) (color d)) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨decode d,?_,?_⟩
  · rintro ⟨⟨s,b⟩,e⟩
    simp [keys,aux,color,decode,Function.update_of_ne e.property.1.ne]
  rintro ⟨⟨e,s⟩,b⟩
  simp [keys,aux,color,decode,Function.update_of_ne e.property.1.ne]

theorem has (hd : 3 ≤ d) (M : ℕ) (hM : 0 < M) :
    ∃ k : ℕ, 0 < k ∧ M ∣ k ∧ Has d (fun x y : Fin (k+1) × Bool => x.1 ≠ y.1) := by
  haveI : Nonempty (E d) :=
    ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp,by simp⟩⟩
  obtain ⟨F,field,fin,P,hq,hm⟩ := available (Tags d) M hM (bound (Fin d) (Tags d) + 1)
  obtain ⟨f,hf⟩ := P.realize_edges (color d) (by omega)
  have flip (x y : ZMod 2) : x-y = y-x := by
    rw [← ZMod.neg_eq_self_mod_two (x-y),neg_sub]
  let D := starterOfKeys P f (aux d) (color d) (fun _ _ h => h)
    (fun _ _ h => h.symm) flip hf (keys_bijective d)
  have hcl : Has d (fun x y : Fin d => x ≠ y) :=
    (Has.single univ (by simp)).mono_eq (fun _ _ => by simp)
  have h := D.full hcl
  let k := Fintype.card F - 1
  let e : F ≃ Fin (k+1) := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; unfold k; omega)
  let a : ZMod 2 ≃ Bool := Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_bool])
  refine ⟨k,by unfold k; omega,hm,h.transfer (e.prodCongr a) ?_⟩
  intro x y
  exact not_congr e.injective.eq_iff.symm

end Binary

/-- The missing pairs are exactly the pairs with the same field coordinate. -/
theorem field_pairs (d : ℕ) (hd : 3 ≤ d) (M : ℕ) (hM : 0 < M) :
    ∃ k : ℕ, 0 < k ∧ M ∣ k ∧ Has d (fun x y : Fin (k+1) × Bool => x.1 ≠ y.1) :=
  Binary.has d hd M hM

end TorsionRealization.Design
