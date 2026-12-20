import WiringDegrees
import SupplyMatching
import SpecialDefs
import BlocksSynchronization

/-!
# Allocating factors of the core to the special points

A ticket corresponds to two points. The two signs are kept separate even
when the label is its own inverse. Use one column per (ticket, sign),
leaving enough columns free for the reserve and all kernel switches.
-/
namespace TorsionRealization.Wiring
open Finset Graph Round
open scoped Classical
noncomputable section
variable {n y t : ℕ} {S A : Type} [AddCommGroup A] (Q : Requests A S)

def signed (k : Ticket Q) (i : Bool) : NZ A :=
  if i then ⟨-Q.label k.1,neg_ne_zero.mpr (Q.nz _)⟩ else ⟨Q.label k.1,Q.nz _⟩

def demand (y : ℕ) (k : Ticket Q) (i : Bool) : ℕ :=
  3*y+1 + if i && Q.exceptional k.1 then 1 else 0

variable [NeZero n]
def mate (hn : Odd n) (j : ZMod n) (p : Point n) := ((atPoint hn p).symm j).val

lemma mate_ne (hn : Odd n) (j : ZMod n) (p : Point n) : mate hn j p ≠ p :=
  ((atPoint hn p).symm j).2

lemma mate_of (hn : Odd n) {p q : Point n} {j : ZMod n} (ne : p ≠ q)
    (e : color p q = j) : mate hn j p = q := by
  subst j
  exact congrArg Subtype.val ((atPoint hn p).symm_apply_apply ⟨q,ne.symm⟩)

lemma mate_inv (hn : Odd n) (j : ZMod n) : Function.Involutive (mate hn j) := by
  intro p
  apply mate_of hn (mate_ne hn _ _)
  rw [Round.comm]
  exact (atPoint hn p).apply_symm_apply j

variable [Fintype A] (b : Batches n t A)

/-- Extra colors belong to late columns. The two destinations of one
selected edge are paired by toggling the second coordinate of a site. -/
structure Supply (y : ℕ) where
  col : Site Q → Fin t
  late : ∀ x, Fintype.card A + 1 ≤ (col x).val
  inj : Function.Injective col
  send : Ticket Q → Bool → Point n → Bool → Prop
  count : ∀ k i e, hits (fun p => send k i p e) = demand Q y k i
  flip : ∀ {k i p e q}, send k i p e → p ≠ q →
    color p q = b.code (signed Q k i,col (k,i)) → send k i q (!e)
  unique : ∀ {k p i j e f}, send k i p e → send k j p f → (i = j ↔ e = f)

lemma supply [Fintype S] (hn : Odd n) (ht : Fintype.card A + 1 + Fintype.card (Site Q) ≤ t)
    (hy : 2 * (3*y+2) ≤ n+1) : Nonempty (Supply Q b y) := by
  let col (x : Site Q) : Fin t :=
    ⟨Fintype.card A + 1 + (Fintype.equivFin (Site Q) x).val,
      by have := (Fintype.equivFin (Site Q) x).isLt; omega⟩
  let f (k : Ticket Q) (i : Bool) := mate hn (b.code (signed Q k i,col (k,i)))
  have h (k : Ticket Q) : Nonempty (Routing (f k) (demand Q y k)) := by
    apply routing _ _ (fun _ => mate_inv _ _) (fun _ => mate_ne _ _)
    intro i
    rw [Fintype.card_option,ZMod.card]
    unfold demand
    split <;> omega
  let R (k : Ticket Q) := (h k).some
  refine ⟨col,fun _ => Nat.le_add_right _ _,?_,fun k => (R k).send,
    fun k => (R k).count,?_,fun {k} => (R k).unique⟩
  · intro x z e
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  · intro k i p e q a ne he
    have hh := (R k).flip a
    change (R k).send i (mate hn (b.code (signed Q k i,col (k,i))) p) (!e) at hh
    rwa [mate_of hn ne he] at hh

end
end TorsionRealization.Wiring
