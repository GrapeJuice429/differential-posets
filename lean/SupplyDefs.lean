import BlocksCount

/-!
# Routing two matchings to a pair of points

For either of the two colors the ends of a selected edge are sent to
opposite members of the pair. No other incident edge of this pair of
colors may use the same destination from a given source.
-/
namespace TorsionRealization
open Function

structure Routing {P : Type} [Fintype P] (f : Bool → P → P) (m : Bool → ℕ) where
  send : Bool → P → Bool → Prop
  count : ∀ i b, hits (fun p => send i p b) = m i
  flip : ∀ {i p b}, send i p b → send i (f i p) (!b)
  unique : ∀ {i j p b c}, send i p b → send j p c → (i = j ↔ b = c)

end TorsionRealization
