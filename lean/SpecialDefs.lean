import DesignSixDefs
import BlocksLocal

/-! # The local interface for ordinary and exceptional special points -/
namespace TorsionRealization.Special
open Finset
open scoped Classical
noncomputable section

inductive Tag where
  | blank
  | pos
  | neg
  | apex
  deriving DecidableEq

/-- The two sign classes are disjoint even when a is its own inverse. -/
def weight {A : Type} [AddCommGroup A] (a : A) : Tag → A
  | .blank => 0
  | .pos => a
  | .neg => -a
  | .apex => a

variable {V : Type}

/-- All nonblank counts for a star. -/
structure Counts (y : ℕ) (ex : Bool) (S : Finset V) (c : V → Tag) : Prop where
  pos : hits (fun v : S => c v = .pos) = 3*y + 1
  neg : hits (fun v : S => c v = .neg) = 3*y + 1 + if ex then 1 else 0
  apex : hits (fun v : S => c v = .apex) = if ex then 1 else 0

structure Local (d r : ℕ) (S : Finset V) (c : V → Tag) (F : Finset (Finset V)) : Prop where
  pp : PairPartition S F
  edge : ∀ v ∈ S, c v = .pos ∨ c v = .neg → 2 * reps F v = r+2
  low : ∀ v ∈ S, c v = .blank → 2 * reps F v < r+2
  three : ∀ v ∈ S, c v = .apex → 3 * reps F v = r+3
  valid : ∀ {A : Type} [AddCommGroup A] (a : A), d • a = 0 → Valid F (weight a ∘ c)
  force : ∀ {A : Type} [AddCommGroup A] (f : V → A) (a : A), Valid F f →
    (∀ v ∈ S, c v ≠ .apex → f v = weight a (c v)) → ∀ v ∈ S, f v = weight a (c v)

/-- Local completion at the special points. -/
def Construction : Prop :=
  ∀ {d y u : ℕ}, 8 ≤ d → 4 ≤ u → 3*y = (d-1)*u → Design.SixInput d y →
    ∀ {V : Type} {ex : Bool} {S : Finset V} {c : V → Tag},
    S.card = 2*d*u+1 → Counts y ex S c → ∃ F, Local d (2*d*u) S c F

end
end TorsionRealization.Special
