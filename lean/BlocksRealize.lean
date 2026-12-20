import BlocksSynchronization
import TorsionPairing

/-! # Realization of every quotient of the core label group -/
namespace TorsionRealization
open Finset Matrix
open scoped Classical
noncomputable section

/-- A single prefix, an ordinary differential poset extending it, and
the abelian groups computed on that very prefix. -/
def Realized (r : ℕ) (H : Type) [AddCommGroup H] : Prop :=
  ∃ (P V B : Type) (_ : Fintype P) (_ : Fintype V) (_ : Fintype B)
    (D : Matrix V P ℤ) (C : Matrix B V ℤ), Occurs r D C ∧
    Nonempty (Cok Cᵀ ≃+ H) ∧ Nonempty (TorCok C ≃+ H)

variable {P V A H X : Type} [Fintype P] [Fintype V] [AddCommGroup A] [AddCommGroup H]
  {r : ℕ} {S : Stars r P V}

lemma Layout.realized (L : Layout S) (e : Cok L.Cᵀ ≃+ H) : Realized r H :=
  ⟨P,V,L.Top,inferInstance,inferInstance,inferInstance,S.D,L.C,L.occurs,⟨e⟩,⟨(torCokTranspose L.C L.injective).trans e⟩⟩

namespace Round.Batches
variable {n t : ℕ} [NeZero n] (b : Batches n t A) {π : A →+ H} (s : Switch π t)
  (hn : Odd n)

include hn in
theorem identify (onto : Function.Surjective π)
    {F : Point n → Finset (Finset (Graph.Line (Point n)))}
    (L : ∀ p, Core.Local (n+1) ((plane n).star p) ((b.net s).a p) (F p)) :
    ∃ e : Cok ((b.net s).layout L).Cᵀ ≃+ H,
      ∀ v, e (cls ((b.net s).layout L).C v) = π (paint b.base v) := by
  let a := (b.net s).layout L
  obtain ⟨g,hg⟩ := (b.net s).local_maps L
  obtain ⟨back, hb⟩ := b.forced s hn onto (cls a.C) g hg
  exact Presentation.identify a.C
    ((b.net s).project L π (π ∘ paint b.base) (fun p v _ => b.agree s p v))
    (onto.comp (b.surj hn)) back hb

include hn s b in
theorem realize [Fintype A] [Fintype X] (m : Core.Model (n+1) A X)
    (onto : Function.Surjective π) (dt : t = Fintype.card X) :
    Realized (n+1) H := by
  have ex (p : Point n) : ∃ F, Core.Local (n+1) ((plane n).star p) ((b.net s).a p) F :=
    m.realize ((plane n).size p) (fun a ha => (b.count s hn p a ha).trans dt)
  choose F L using ex
  obtain ⟨e,_⟩ := b.identify s hn onto L
  exact ((b.net s).layout L).realized e

end Round.Batches

namespace Core.Model
variable [Fintype A] [Fintype X] (m : Model r A X)
include m

lemma room_index : Fintype.card A + 1 ≤ Fintype.card X := by
  have := m.room
  have := m.balance
  omega

lemma parameter_lower : 9 ≤ r := by
  rw [m.param]
  exact Nat.mul_le_mul m.large (show 3 ≤ Fintype.card X - 1 by have := m.indices; omega)

lemma colors : (Fintype.card A - 1) * Fintype.card X + 1 ≤ r := by
  have h := slots_size m.O m.large m.balance
  rw [slots_count] at h
  have := m.room
  have := m.param
  omega

/-- Any onto homomorphism can be imposed at the distinguished star. -/
theorem realize_quotient (ev : Even r) (π : A →+ H) (onto : Function.Surjective π) :
    Realized r H := by
  have hr := m.parameter_lower
  have cap := m.colors
  obtain ⟨s⟩ := Round.switching π m.large m.room_index
  cases r with
  | zero => omega
  | succ n =>
    haveI : NeZero n := ⟨by omega⟩
    have hn : Odd n := by rw [Nat.odd_iff]; rw [Nat.even_iff] at ev; omega
    let b : Round.Batches n (Fintype.card X) A :=
      Round.Batches.consecutive (by have := m.indices; omega) (by omega)
    exact b.realize s hn m onto rfl

end Core.Model
end
end TorsionRealization
