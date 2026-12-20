import TorsionRealization
open TorsionRealization Finset TorsionRealization.RankOne
open scoped Classical
noncomputable section
namespace VerifyTorsion
open Round Round.Tour

theorem small_excluded (a b : ZMod 1) : ¬ Hamilton a b :=
  fun h => (by decide : ¬ 3 ≤ 1) h.1

def factor {n : ℕ} (j : ZMod n) (p q : Point n) : Prop :=
    (p = none ∧ q = some j) ∨ (q = none ∧ p = some j) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n / 2 ∧
        ((p = some (j-k) ∧ q = some (j+k)) ∨ (q = some (j-k) ∧ p = some (j+k)))

theorem paper_tour (n : ℕ) (hn : Odd n) (hs : 3 ≤ n) (j : ZMod n) :
  ∃ e : Fin (n+1) ≃ Point n, ∀ i q, q ≠ e i →
    ((factor j (e i) q ∨ factor (j+1) (e i) q) ↔ q = e (i+1) ∨ q = e (i-1)) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨_,e,edge⟩ := hamilton j hn hs
  refine ⟨e,fun i q h => ?_⟩
  simpa only [midpoint j hn _ _ h.symm,midpoint (j+1) hn _ _ h.symm,factor] using edge i q h

theorem exact_switch {A H : Type} [AddCommGroup A] [Fintype A] [AddCommGroup H]
    (π : A →+ H) (onto : Function.Surjective π)
    (h : 3 ≤ Fintype.card A) {t n : ℕ} (ht : Nat.log 2 (Fintype.card A)+2 ≤ t)
    (hn : Odd n) (b : Batches n t A) :
  ∃ s : Switch π t,
    (∀ a : NZ A, ∃ j : ZMod n, 3 ≤ n ∧ Hamilton j (j+1) ∧
      ∀ k, k = j ∨ k = j+1 → b.read s.perm k = a.val ∧ b.base k = a.val) ∧
    (∀ i, s.perm i = Equiv.refl _ ∨ ∃ a b : NZ A, a ≠ b ∧ s.perm i = Equiv.swap a b) ∧
    (∀ i, Nat.log 2 (Fintype.card A)+2 ≤ i.val → s.perm i = Equiv.refl _) ∧
    ∀ {G : Type} [AddCommGroup G] (g : A →+ G),
      (∀ i a, g (s.perm i a) = g a) ↔ ∃ l : H →+ G, ∀ a, l (π a) = g a := by
  letI : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨s,stop,sw⟩ := sparse_switch π h ht
  refine ⟨s,?_,sw,stop,?_⟩
  · intro a
    obtain ⟨j,tour,keep⟩ := reserved s b a hn
    exact ⟨j,tour.1,tour,keep⟩
  · intro G _ g
    constructor
    · intro same
      exact factor_onto π onto g (s.kill g same)
    · rintro ⟨l,hl⟩ i a
      rw [← hl,← hl,s.proj]

theorem generator_subgroup_bound {A : Type} [AddCommGroup A] [Fintype A] (J : AddSubgroup A) :
    ∃ s : Finset A, 0 ∉ s ∧ AddSubgroup.closure (s : Set A) = J ∧
     s.card ≤ Nat.log 2 (Nat.card J) := by
  obtain ⟨s,hz,hj,hp,_⟩ := generator_budget J
  exact ⟨s,hz,hj,Nat.le_log_of_pow_le (by decide) hp⟩

open Design.Cover
def pairOfTriangles (x y : Fin 6) : Prop := x.val / 3 = y.val / 3 ∧ x ≠ y
theorem missing_triangles :
   ∃ B : ℕ, ∀ k ≥ B, ∃ F : Finset (Finset (Ground k (Fin 6))),
    (∀ b ∈ F, b.card = 3) ∧ ∀ x y, x ≠ y →
      (F.filter (fun b => x ∈ b ∧ y ∈ b)).card = if forbidden pairOfTriangles x y then 0 else 1 := by
  convert explicit_copies (d := 3) (by decide) (by simp) (by decide) pairOfTriangles ?_ ?_ ?_ ?_ using 1
  · congr! 16
  · exact fun _ _ h => h.2
  · exact fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  · unfold pairOfTriangles
    convert (by decide : ∀ x : Fin 6, 3-1 ∣ (univ.filter (fun y : Fin 6 => x.val / 3 = y.val / 3 ∧ x ≠ y)).card) using 1
    congr! 10
  · unfold pairOfTriangles
    convert (by decide : 3*(3-1) ∣ ∑ x : Fin 6, (univ.filter (fun y : Fin 6 => x.val / 3 = y.val / 3 ∧ x ≠ y)).card) using 1
    congr! 10

example : Wiring.modulus 64 8 2 = 768 := by decide

theorem all_four_on_actual_orders :
  ∃ B : ℕ, ∀ r ≥ B, 768 ∣ r →
    ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
      (pin : P) (D : ZMod 4 → Layout S) (p : ℕ → ℕ),
    (∀ i j, i ≠ j → OneStar pin (D i) (D j) ∧ (D i).family pin ≠ (D j).family pin) ∧
    ∀ j, ∃ (X : Type) (_ : PartialOrder X) (o : Differential.Ordinary r p X)
       (a : P ≃ Fin (p 1)) (b : V ≃ Fin (p 2)) (c : (D j).Top ≃ Fin (p 3)),
         (∀ i k, upZ o 1 (b i) (a k) = S.D i k) ∧
         (∀ i k, upZ o 2 (c i) (b k) = (D j).C i k) ∧
         Infinite X ∧ Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧ HasResidue (ordinaryMarked o) j := by
  obtain ⟨B,h⟩ := TorsionRealization.Binary.four_one_star
  refine ⟨B,?_⟩
  intro r hr div
  obtain ⟨P,V,_,_,S,pin,D,p,every,pair⟩ := h r hr div
  refine ⟨P,V,inferInstance,inferInstance,S,pin,D,p,
      fun i j ne => ⟨(pair i j ne).1,(pair i j ne).2.2.1⟩,?_⟩
  intro j
  obtain ⟨X,po,o,a,b,c,eq₁,eq₂,_,_,⟨iso⟩⟩ := (every j).1.upZ
  have rj := (every j).2.map iso.symm
  refine ⟨X,po,o,a,b,c,eq₁,eq₂,TorsionRealization.Paper.infinite_order o,?_,rj⟩
  exact ⟨((torMark _ (ordinary_prefix o).injective).trans rj.choose.coords).trans (unitCoords 2).symm⟩

end VerifyTorsion
#print axioms VerifyTorsion.small_excluded
#print axioms VerifyTorsion.paper_tour
#print axioms VerifyTorsion.exact_switch
#print axioms VerifyTorsion.generator_subgroup_bound
#print axioms VerifyTorsion.missing_triangles
#print axioms VerifyTorsion.all_four_on_actual_orders
