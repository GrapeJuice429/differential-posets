import DesignBatches

/-!
# Completing the spokes by grouping the auxiliary vertices

Each batch gives one clique for each auxiliary position. Changing
its center does not change the edges between auxiliary vertices.
-/
namespace TorsionRealization.Design.Ports.Bins
open Finset
open scoped Classical
noncomputable section
variable {V E I : Type} {s : ℕ} {u : Ports E V}
  (b : Bins u (s+1) I) (z : E × Fin s ↪ V)

def group (p : I × Fin s) (x : V) : Prop := ∃ j, z (b.edge p.1 j,p.2) = x

def bands (x y : V) : Prop := x ≠ y ∧ ∃ p, b.group z p x ∧ b.group z p y

def block (p : I × Fin s) (x : V) := b.x p.1 = x ∨ b.group z p x

variable {b z}

lemma group_rail {p x} (h : b.group z p x) : u.Rail z (b.x p.1) x := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨_,b.occurs p.1 j, p.2,rfl⟩

lemma not_in (fr : u.Fresh z) (i : I) (a : E × Fin s) : b.x i ≠ z a := by
  obtain ⟨k,hk⟩ := b.occurs i 0
  rw [← hk]
  exact fr _ _ _

lemma common {p q x} (h : b.group z p x) (k : b.group z q x) :
    p.2 = q.2 ∧ ∃ e, (∃ j, b.edge p.1 j = e) ∧ (∃ j, b.edge q.1 j = e) ∧ Seat z e x := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,eq⟩ := k
  have e := Prod.mk.inj (z.injective eq)
  exact ⟨e.2.symm,_,⟨i,rfl⟩,⟨j,e.1⟩,_,rfl⟩

lemma same_center {p q x} (eq : b.x p.1 = b.x q.1) (h : b.group z p x)
    (k : b.group z q x) : p=q := by
  obtain ⟨he,_,l,r,_⟩ := common h k
  exact Prod.ext (b.unique eq l r) he

lemma distinct {p x y e} (n : x ≠ y) (gx : b.group z p x) (gy : b.group z p y)
    (sx : Seat z e x) (sy : Seat z e y) : False := by
  obtain ⟨i,rfl⟩ := gx
  obtain ⟨j,rfl⟩ := gy
  have h := sx.unique (show Seat z (b.edge p.1 i) _ from ⟨p.2,rfl⟩)
  have k := sy.unique (show Seat z (b.edge p.1 j) _ from ⟨p.2,rfl⟩)
  exact n (by rw [← h,← k])

lemma apart {x y} (h : b.bands z x y) (k : Ring z x y) : False := by
  obtain ⟨n,_,gx,gy⟩ := h
  obtain ⟨_,_,sx,sy⟩ := k
  exact distinct n gx gy sx sy

lemma groups_linear (hu : u.Simple) {p q x y} (n : x ≠ y) (hx : b.group z p x)
    (hy : b.group z p y) (kx : b.group z q x) (ky : b.group z q y) : p=q := by
  obtain ⟨hp,e,pe,qe,sx⟩ := common hx kx
  obtain ⟨_,f,pf,qf,sy⟩ := common hy ky
  have ne : e ≠ f := by rintro rfl; exact distinct n hx hy sx sy
  exact Prod.ext (b.two_edges hu ne pe qe pf qf) hp

lemma block_linear (hu : u.Simple) (fr : u.Fresh z) {p q x y}
    (n : x ≠ y) (hx : b.block z p x) (hy : b.block z p y)
    (kx : b.block z q x) (ky : b.block z q y) : p=q := by
  have no {i q x} (h : b.x i = x) (g : b.group z q x) : False := by
    obtain ⟨j,e⟩ := g
    exact not_in (b := b) fr i _ (h.trans e.symm)
  rcases hx with hx|hx <;> rcases kx with kx|kx
  · rcases hy with hy|hy
    · exact (n (hx.symm.trans hy)).elim
    rcases ky with ky|ky
    · exact (no ky hy).elim
    exact same_center (hx.trans kx.symm) hy ky
  · exact (no hx kx).elim
  · exact (no kx hx).elim
  rcases hy with hy|hy <;> rcases ky with ky|ky
  · exact same_center (hy.trans ky.symm) hx kx
  · exact (no hy ky).elim
  · exact (no ky hy).elim
  exact groups_linear hu n hx hy kx ky

lemma include_rail {x y} (b : Bins u (s+1) I) (h : u.Rail z x y) :
    ∃ p, b.x p.1 = x ∧ b.group z p y := by
  obtain ⟨e,hx,a,rfl⟩ := h
  obtain ⟨i,hi,j,he⟩ := b.cover e _ hx
  exact ⟨(i,a),hi,j,by simp [he]⟩

theorem complete [Fintype I] (b : Bins u (s+1) I) (fr : u.Fresh z) (hu : u.Simple) :
    Has (s+2) (fun x y => u.Rails z x y ∨ b.bands z x y) := by
  let enum (p : I × Fin s) : Option (Fin (s+1)) → V
    | none => b.x p.1
    | some j => z (b.edge p.1 j,p.2)
  have inj (p) : Function.Injective (enum p) := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (not_in (b := b) fr _ _ h).elim
    · exact (not_in (b := b) fr _ _ h.symm).elim
    · exact congrArg some (b.inject _ (congrArg Prod.fst (z.injective h)))
  have mem (p x) : (∃ i, enum p i = x) ↔ b.block z p x := by
    constructor
    · rintro ⟨_|j,h⟩
      · exact .inl h
      · exact .inr ⟨j,h⟩
    · rintro (h|⟨j,h⟩)
      · exact ⟨none,h⟩
      · exact ⟨some j,h⟩
  refine (Has.family (b.block z) enum (by simp) inj mem
    (fun _ _ _ _ => block_linear hu fr)).mono_eq ?_
  intro x y
  constructor
  · rintro ⟨n,p,h|h,k|k⟩
    · exact (n (h.symm.trans k)).elim
    · exact .inl (.inl (h ▸ group_rail k))
    · exact .inl (.inr (k ▸ group_rail h))
    · exact .inr ⟨n,p,h,k⟩
  · rintro (h|⟨n,p,x,y⟩)
    · rcases h with h|h
      · obtain ⟨p,hp,k⟩ := b.include_rail h
        exact ⟨fr.rail_ne h,p,.inl hp,.inr k⟩
      · obtain ⟨p,hp,k⟩ := b.include_rail h
        exact ⟨(fr.rail_ne h).symm,p,.inr k,.inl hp⟩
    · exact ⟨n,p,.inr x,.inr y⟩

end
end TorsionRealization.Design.Ports.Bins
