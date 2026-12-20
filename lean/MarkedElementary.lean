import MarkedRealization
import MarkedSmith
import TorsionCritical

/-!
# All elementary cases with the same Smith forms and different critical groups

These assertions concern the actual integer up maps of a family of
ordinary orders on a single rank sequence. The parameter may be chosen
in a progression of positive multiples of the prime.
-/
namespace TorsionRealization
open Function Matrix Differential
open scoped Classical
noncomputable section

/-- An ordinary order with a specified rank sequence and a unit row
for each column in every up map other than U₂. -/
structure ExampleOrder (r : ℕ) (a : ℕ → ℕ) where
  X : Type
  [po : PartialOrder X]
  o : Ordinary r a X
  units : ∀ n, n ≠ 2 → UnitRows (upZ o n)

attribute [instance] ExampleOrder.po

variable {r : ℕ} {a : ℕ → ℕ}
namespace ExampleOrder

def critical (q : ExampleOrder r a) (p : ℕ) [Fact p.Prime] :=
  pRank p (TorCok (criticalMatrix r (upZ q.o 2)))

variable {p k : ℕ} [Fact p.Prime] {s : Fin (k+1)} (q : ExampleOrder r a)
    (f : Isometry (ordinaryMarked q.o) (elementary p k s.val))

def transpose (f : Isometry (ordinaryMarked q.o) (elementary p k s.val)) :
    Cok (upZ q.o 2)ᵀ ≃+ (Fin k → ZMod p) :=
  ((markEquiv _ (ordinary_prefix q.o).injective).trans f.markEquiv).trans
    (elementaryMark _ _ _ (Nat.le_of_lt_succ s.isLt))

include f in
theorem data (hp : p ∣ r) :
    Nonempty (TorCok (upZ q.o 2) ≃+ (Fin k → ZMod p)) ∧
    Nonempty (GramGroup q.o ≃+ ElementaryG p k s.val) ∧
    Module.finrank (ZMod p) (modKernel p (upZ q.o 2)) = k ∧
    kernelDotRank p (upZ q.o 2) = s.val ∧
    q.critical p = a 3 - a 2 - 1 + (2*k-s.val) := by
  have hs := Nat.le_of_lt_succ s.isLt
  have h := ordinary_prefix q.o
  obtain ⟨rank,dot⟩ := elementary_ranks _ _ _ _ h.injective hs f
  refine ⟨⟨elementaryTor _ _ _ _ h.injective hs f⟩,⟨f.toAddEquiv⟩,rank,dot,?_⟩
  simpa only [critical,Fintype.card_fin] using elementary_critical_rank h p hp hs f

end ExampleOrder

theorem TogetherMarked.orders {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)]
    {Y : ∀ i, Marked (A i)} (h : TogetherMarked r Y) :
    ∃ (a : ℕ → ℕ) (q : I → ExampleOrder r a),
      ∀ i, Nonempty (Isometry (ordinaryMarked (q i).o) (Y i)) := by
  obtain ⟨P,V,_,_,S,p,L,_,each⟩ := h
  have ex (i : I) : ∃ q : ExampleOrder r L.sizes,
      Nonempty (Isometry (ordinaryMarked q.o) (Y i)) := by
    obtain ⟨M,h₁,_,_,_,⟨f⟩,_⟩ := each i
    have refl : Reflected L.sizes M := by rw [h₁.sizes]; exact M.reflected
    obtain ⟨X,po,o,_,b,c,_,eq,_,hu⟩ := refl
    let u := Reindex.gram c b eq M.injective (ordinary_prefix o).injective
    exact ⟨⟨X,o,hu⟩,⟨u.trans f⟩⟩
  choose q hq using ex
  exact ⟨L.sizes,q,hq⟩

/-- For all k+1 choices of s there are common rank sizes and one Smith
diagonal in every degree, while the critical p-rank distinguishes all
members. This proves both the dot-rank assertion and the variation in (8). -/
theorem elementary_family (p k : ℕ) [Fact p.Prime] :
    ∃ L : ℕ, 0 < L ∧ p ∣ L ∧ ∀ r : ℕ, 0 < r → L ∣ r →
    ∃ (a : ℕ → ℕ) (q : Fin (k+1) → ExampleOrder r a) (d : (n : ℕ) → Fin (a n) → ℕ),
      Injective (fun s => (q s).critical p) ∧
      ∀ s, SameSmith (q s).o d ∧
        Nonempty (Isometry (ordinaryMarked (q s).o) (elementary p k s.val)) ∧
        Nonempty (TorCok (upZ (q s).o 2) ≃+ (Fin k → ZMod p)) ∧
        Nonempty (GramGroup (q s).o ≃+ ElementaryG p k s.val) ∧
        Module.finrank (ZMod p) (modKernel p (upZ (q s).o 2)) = k ∧
        kernelDotRank p (upZ (q s).o 2) = s.val ∧
        (q s).critical p = a 3 - a 2 - 1 + (2*k-s.val) := by
  let Y := fun s : Fin (k+1) => elementary p k s.val
  obtain ⟨L,hL,all⟩ := simultaneous_marked (A := fun s : Fin (k+1) => ElementaryG p k s.val) Y
  refine ⟨L*p,Nat.mul_pos hL (NeZero.pos p),dvd_mul_left _ _,?_⟩
  intro r hr h
  have hp : p ∣ r := (dvd_mul_left p L).trans h
  obtain ⟨a,q,hq⟩ := (all r hr ((dvd_mul_right _ _).trans h)).orders
  let f (s) := (hq s).some
  obtain ⟨d,hd⟩ := choose_smith (q 0).o ((q 0).transpose (f 0))
  refine ⟨a,q,d,?_,fun s => ⟨hd _ (q s).units ((q s).transpose (f s)),hq s,
    (q s).data (f s) hp⟩⟩
  intro x y he
  have hx := ((q x).data (f x) hp).2.2.2.2
  have hy := ((q y).data (f y) hp).2.2.2.2
  change (q x).critical p = (q y).critical p at he
  apply Fin.ext
  omega

end
end TorsionRealization
