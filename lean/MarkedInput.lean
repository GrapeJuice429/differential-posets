import TorsionOuter

/-!
# Choosing labels and integral representatives for the marked construction

Index one job by each required pair of ordinary points or set of six
exceptional points. The coefficient for the latter is eleven. The common
lift is fixed before any choice of quotient is made at the first star.
-/
namespace TorsionRealization
open Matrix Function
noncomputable section

structure Requests (A S : Type) [AddCommGroup A] where
  label : S → A
  nz : ∀ s, label s ≠ 0
  exceptional : S → Bool

structure Prescription {ι : Type} (H : Type) [AddCommGroup H]
    (d : ι → ℕ) (e : H ≃+ ((i : ι) → ZMod (d i))) (N : ℕ) (M : Matrix ι ι ℤ)
    (A S : Type) [AddCommGroup A] [Fintype A] [Fintype S] where
  map : A →+ H
  onto : Surjective map
  large : 3 ≤ Fintype.card A
  total : (∑ a : A, a) = 0
  req : Requests A S
  w : A → ι → ℤ
  zero : w 0 = 0
  lifts : ∀ a i, (w a i : ZMod (d i)) = e (map a) i
  signs : ∀ s i j, w (-req.label s) i * w (-req.label s) j =
    w (req.label s) i * w (req.label s) j
  vanish : ∀ i j, (∑ a, w a i * w a j) ≡ 0 [ZMOD (N : ℤ)^2]
  residue : ∀ i j, (∑ s, (if req.exceptional s then (11:ℤ) else 2) *
    w (req.label s) i * w (req.label s) j) ≡ M i j [ZMOD (N : ℤ)^2]

end
end TorsionRealization
