import DesignDegrees

/-! # The edge set of a family of disjoint cliques -/
namespace TorsionRealization.Design
open Finset
open scoped Classical
noncomputable section
variable {I J V E : Type} {d s : ℕ}

/-- A uniform, linear family of subsets specified by enumerating each block. -/
theorem Has.family [Fintype I] [Fintype J] (P : I → V → Prop) (b : I → J → V)
    (card : Fintype.card J = d) (inj : ∀ i, Function.Injective (b i))
    (mem : ∀ i x, (∃ j, b i j = x) ↔ P i x)
    (lin : ∀ ⦃i j x y⦄, x ≠ y → P i x → P i y → P j x → P j y → i = j) :
    Has d (fun x y => x ≠ y ∧ ∃ i, P i x ∧ P i y) := by
  have h (i) := Has.single (univ.image (b i)) (by
    rw [card_image_of_injective _ (inj i),card_univ,card])
  have h' (i) : Has d (fun x y => x ≠ y ∧ P i x ∧ P i y) :=
    (h i).mono_eq fun x y => by simp only [mem_image,mem_univ,true_and,mem]
  exact (Has.collect h' (fun _ _ _ _ h k => lin h.1 h.2.1 h.2.2 k.2.1 k.2.2)).mono_eq
    fun _ _ => by simp only [exists_and_left]

namespace Ports
variable {u : Ports E V} {z : E × Fin s ↪ V}

/-- The auxiliary vertices lie outside the old graph. -/
def Fresh (u : Ports E V) (z : E × Fin s ↪ V) : Prop :=
  ∀ e i a, u e i ≠ z a

def Occupied (u : Ports E V) (x : V) := ∃ e, u.atEdge e x

def Seat (z : E × Fin s ↪ V) (e : E) (x : V) := ∃ a, z (e,a) = x

def Ring (z : E × Fin s ↪ V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ e, Seat z e x ∧ Seat z e y

def Rail (u : Ports E V) (z : E × Fin s ↪ V) (x y : V) : Prop :=
  ∃ e, u.atEdge e x ∧ Seat z e y

def Rails (u : Ports E V) (z : E × Fin s ↪ V) (x y : V) : Prop :=
  Rail u z x y ∨ Rail u z y x

def Pocket (u : Ports E V) (z : E × Fin s ↪ V) (e : E) (x : V) :=
  u.atEdge e x ∨ Seat z e x

lemma Seat.unique {e f : E} {x} (he : Seat z e x) (hf : Seat z f x) : e=f := by
  obtain ⟨i,rfl⟩ := he
  obtain ⟨j,h⟩ := hf
  exact congrArg Prod.fst (z.injective h.symm)

lemma Fresh.avoid (fr : u.Fresh z) {e f x} (h : u.atEdge e x) (k : Seat z f x) : False := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,he⟩ := k
  exact fr e i _ he.symm

lemma Fresh.not_on (fr : u.Fresh z) {x} (h : u.Occupied x) (k : x ∈ Set.range z) : False := by
  obtain ⟨e,i,rfl⟩ := h
  obtain ⟨j,he⟩ := k
  exact fr e i j he.symm

lemma Seat.range {e x} (h : Seat z e x) : x ∈ Set.range z :=
  let ⟨a,he⟩ := h; ⟨(e,a),he⟩

lemma Fresh.rail_ne (fr : u.Fresh z) {x y} (h : u.Rail z x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,hx,hy⟩ := h
  exact fr.avoid hx hy

lemma Fresh.linear (fr : u.Fresh z) (hu : u.Simple) {e f x y}
    (n : x ≠ y) (h : u.Pocket z e x) (k : u.Pocket z e y)
    (h' : u.Pocket z f x) (k' : u.Pocket z f y) : e=f := by
  rcases h with hx|hx <;> rcases h' with fx|fx
  · rcases k with hy|hy <;> rcases k' with fy|fy
    · exact hu.unique n hx hy fx fy
    · exact (fr.avoid hy fy).elim
    · exact (fr.avoid fy hy).elim
    · exact hy.unique fy
  · exact (fr.avoid hx fx).elim
  · exact (fr.avoid fx hx).elim
  exact hx.unique fx

theorem with_edges [Fintype E] (fr : u.Fresh z) (hu : u.Simple) :
    Has (s+2) (fun x y => u.rel x y ∨ u.Rails z x y ∨ Ring z x y) := by
  let enum (e : E) : Bool ⊕ Fin s → V := Sum.elim (u e) (fun a => z (e,a))
  have inj (e) : Function.Injective (enum e) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hu.inj e h)
    · exact (fr e i _ h).elim
    · exact (fr e j _ h.symm).elim
    · exact congrArg Sum.inr (congrArg Prod.snd (z.injective h))
  have mem (e) (x) : (∃ i, enum e i = x) ↔ u.Pocket z e x := by
    simp [enum,Pocket,atEdge,Seat]
  refine (Has.family (u.Pocket z) enum (by simp [Nat.add_comm]) inj mem
    (fun _ _ _ _ => fr.linear hu)).mono_eq ?_
  intro x y
  constructor
  · rintro ⟨n,e,h|h,k|k⟩
    · exact .inl ⟨n,e,h,k⟩
    · exact .inr (.inl (.inl ⟨e,h,k⟩))
    · exact .inr (.inl (.inr ⟨e,k,h⟩))
    · exact .inr (.inr ⟨n,e,h,k⟩)
  · rintro (⟨n,e,h,k⟩|l|⟨n,e,h,k⟩)
    · exact ⟨n,e,.inl h,.inl k⟩
    · rcases l with h|h
      · have n := fr.rail_ne h
        obtain ⟨e,h,k⟩ := h
        exact ⟨n,e,.inl h,.inr k⟩
      · have n := fr.rail_ne h
        obtain ⟨e,h,k⟩ := h
        exact ⟨n.symm,e,.inr k,.inl h⟩
    · exact ⟨n,e,.inr h,.inr k⟩

end Ports
end
end TorsionRealization.Design
