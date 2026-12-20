import DesignResidueAxis

/-!
# A finite tile with an independent copy of the target holes

Every edge restored by the switch changes the first coordinate.
Reserve the second coordinate for disjoint copies of the missing graph.
-/
namespace TorsionRealization.Design.Residue
open Function Finset
open scoped Classical
noncomputable section

variable {B U K I : Type} {d : ℕ}
    {X : B → B → Prop} {P : B → U → Prop} {Y : U → U → Prop}

def restored (P : B → U → Prop) (Y : U → U → Prop) (i j : Cube d B × U) :=
  copies (Cube d B) Y i j ∨ lines P i j

lemma extend [Fintype B] [Fintype U] (hd : 3 ≤ d)
    (h : Has d (blend X (fun b (a : Cube d B × U) => P b a.2) (copies (Cube d B) Y))) :
    Has d (blend X allPairs (restored (d := d) P Y)) := by
  refine (h.join (fill_missing (P := P) hd) ?_).mono_eq ?_
  · rintro (b|a) (c|v) e f
    · exact f
    · exact f e
    · exact f e
    exact f.2.1 e.1
  rintro (b|a) (c|v) <;> simp [blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4,
    allPairs,empty,restored] <;> exact em _

theorem Switch.fill [Fintype B] [Fintype U] (hd : 3 ≤ d)
    (h : Switch d X P Y) :
    Switch d X allPairs (restored (d := d) P Y) := by
  haveI : Nonempty (Cube d B) := ⟨fun _ => ⟨0, by omega⟩⟩
  have k := h.replicate (K := Cube d B)
  exact ⟨extend hd k.off,extend hd k.on⟩

def rows (I : Type) (Y : K → K → Prop) (i j : K × I) := i.2 = j.2 ∧ Y i.1 j.1

theorem Switch.rows [Fintype I] [Nonempty I]
    (h : Switch d X allPairs Y) : Switch d X allPairs (Residue.rows I Y) :=
  (h.replicate (K := I)).transfer (Equiv.prodComm I U) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl)

lemma no_loop (h : Has d Y) (x y) (e : Y x y) : x ≠ y := by
  obtain ⟨_,_,g⟩ := h
  exact ((g _ _).mpr e).1

lemma reverse (h : Has d Y) (x y) (e : Y x y) : Y y x := by
  obtain ⟨_,_,g⟩ := h
  exact (g _ _).mp ((g _ _).mpr e).symm

lemma valency [Fintype U] (h : Has d Y) (x : U) : d-1 ∣ hits (Y x) := by
  obtain ⟨F,p,g⟩ := h
  let through (u : U) (s : F) := x ≠ u ∧ x ∈ s.val ∧ u ∈ s.val
  have one (u : U) :
      hits (through u) = if Y x u then 1 else 0 := by
    split
    · rename_i t
      obtain ⟨n,b,hb,hx,hu⟩ := (g x u).mpr t
      exact hits.eq_one.mpr ⟨⟨b,hb⟩,⟨n,hx,hu⟩,fun c k =>
        Subtype.ext (p.linear n c.2 hb k.2.1 k.2.2 hx hu)⟩
    · rename_i t
      exact hits.eq_zero.mpr fun i k => t ((g _ _).mp ⟨k.1,i,i.2,k.2⟩)
  change _ ∣ ∑ u, if Y x u then 1 else 0
  simp_rw [← one,hits]
  rw [sum_comm]
  apply dvd_sum
  intro b _
  change _ ∣ hits (fun u => through u b)
  by_cases hx : x ∈ b.val
  · rw [hits.congr (q := fun u => u ∈ b.val.erase x) (by intro u; simp [through,hx,ne_comm]),
      hits.member,card_erase_of_mem hx,p.size b.val b.2]
  rw [hits.eq_zero.mpr (by intro u hu; exact hx hu.2.1)]
  exact dvd_zero _

lemma Switch.sep (h : Switch d X allPairs Y) (i j) (e : Y i j) : i ≠ j :=
  fun f => no_loop h.off (.inr i) (.inr j) e (congrArg _ f)

lemma Switch.sym (h : Switch d X allPairs Y) (i j) (e : Y i j) : Y j i :=
  reverse h.off (.inr i) (.inr j) e

lemma Switch.degree [Fintype B] [Fintype U] (h : Switch d X allPairs Y)
    (hb : d-1 ∣ Fintype.card B) (u : U) : d-1 ∣ hits (Y u) := by
  have k := valency h.off (.inr u)
  rw [hits.plus] at k
  change d-1 ∣ hits (fun _ : B => True) + hits (Y u) at k
  rw [hits.all _ (fun _ => trivial),Nat.dvd_add_right hb] at k
  exact k

end
end TorsionRealization.Design.Residue
