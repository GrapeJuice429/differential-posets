import DesignSixAll
import DesignSixCounts

/-! # The three decompositions on explicit finite sets

Every admissible positive x beyond a
fixed threshold for each d has three exact decompositions on explicit
finite index sets. No design definitions appear in this statement. -/
open TorsionRealization.Design
open Finset
namespace TorsionRealization.Design.Cover

def ExactDecomposition (d : ℕ) {V : Type} (R : V → V → Prop) : Prop :=
  ∃ F : Finset (Finset V), (∀ b ∈ F, b.card = d) ∧
    ∀ i j, i ≠ j →
      (R i j → ∃! b, b ∈ F ∧ i ∈ b ∧ j ∈ b) ∧
      (¬ R i j → ∀ b ∈ F, i ∈ b → j ∉ b)

abbrev X (d x : ℕ) := Fin (x+1) ⊕ (Fin ((2*x)/(2*d*(d-1))) × Fin (2*d) × Fin (d-1))
abbrev Y (d x : ℕ) := (Fin (x+1) × Bool) ⊕ (Fin (x/(2*d*(d-1))) × Fin (2*d) × Fin (d-1))

def plus (d x : ℕ) : X d x → X d x → Prop
  | .inl i, .inl j => i ≠ j
  | .inr (i,r,c), .inr (j,s,t) => i ≠ j ∨ (r ≠ s ∧ c ≠ t)
  | _, _ => True

def minus (d x : ℕ) : Y d x → Y d x → Prop
  | .inl (i,_), .inl (j,_) => i ≠ j
  | .inr (i,_,c), .inr (j,_,t) => i ≠ j ∨ c ≠ t
  | _, _ => True

def Requested (d x : ℕ) : Prop :=
    Fintype.card (X d x) = 3*x+1 ∧ Fintype.card (Y d x) = 3*x+2 ∧
    ExactDecomposition d (fun i j : Fin (3*x+1) => i ≠ j) ∧
    ExactDecomposition d (plus d x) ∧ ExactDecomposition d (minus d x)

private lemma read_cover {d : ℕ} {V : Type} {R : V → V → Prop} (h : Has d R) :
    ExactDecomposition d R := by
  obtain ⟨F,k,e⟩ := h
  refine ⟨F,k.size,?_⟩
  intro i j ne
  constructor
  · intro edge
    obtain ⟨_,b,hb,hi,hj⟩ := (e i j).mpr edge
    exact ⟨b,⟨hb,hi,hj⟩,fun c hc => k.linear ne hc.1 hb hc.2.1 hc.2.2 hi hj⟩
  exact fun nonedge b hb hi hj => nonedge ((e i j).mp ⟨ne,b,hb,hi,hj⟩)

private lemma index {d x : ℕ} {J : Type} [Fintype J] (hd : 3 ≤ d)
    (eq : Fintype.card (J × Cell d) = x) :
    Fintype.card J = x / (2*d*(d-1)) := by
  have lt : 0 < 2*d*(d-1) := Nat.mul_pos (by omega) (by omega)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at eq
  rw [← eq,Nat.mul_div_cancel _ lt]

theorem paper_x (d : ℕ) (hd : 3 ≤ d) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ℕ, N ≤ x → 2*d*(d-1) ∣ x → Requested d x := by
  obtain ⟨N,hN⟩ := six_all_large d hd
  refine ⟨N+1,by omega,?_⟩
  intro x hx dv
  obtain ⟨plain,⟨J,_,hj,pos⟩,⟨K,_,hk,neg⟩⟩ := hN x (by omega) dv
  have hp : 2*d*(d-1) ∣ 2*x := dvd_mul_of_dvd_right dv _
  refine ⟨?_,?_,read_cover plain,read_cover ?_,read_cover ?_⟩
  · simp only [X,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.div_mul_cancel hp]
    omega
  · simp only [Y,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.div_mul_cancel dv]
    omega
  · let e := Fintype.equivFinOfCardEq (index hd hj)
    apply pos.transfer (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl _)))
    rintro (i|⟨j,r,c⟩) (l|⟨k,s,t⟩) <;>
      simp [plus,withheld,copies,Grid.hole,e.injective.eq_iff,ne_eq]
    tauto
  · let e := Fintype.equivFinOfCardEq (index hd hk)
    apply neg.transfer (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl _)))
    rintro (⟨i,b⟩|⟨j,r,c⟩) (⟨l,h⟩|⟨k,s,t⟩) <;>
      simp [negative,minus,e.injective.eq_iff,ne_eq]
    tauto

theorem paper_u (d : ℕ) (hd : 8 ≤ d) :
    ∃ U : ℕ, ∀ u : ℕ, U ≤ u → 6*d ∣ u →
      3*((d-1)*u/3) = (d-1)*u ∧ Requested d ((d-1)*u/3) := by
  obtain ⟨N,_,h⟩ := paper_x d (by omega)
  refine ⟨3*N,?_⟩
  intro u hu dv
  obtain ⟨m,hm⟩ := dv
  have eq : (d-1)*u = 3*(2*d*(d-1)*m) := by rw [hm]; ring
  have hq : (d-1)*u/3 = 2*d*(d-1)*m := by rw [eq,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have lower := Nat.le_mul_of_pos_left u (by omega : 0 < d-1)
  exact ⟨by omega,h _ (by omega) ⟨m,hq⟩⟩

theorem nonvacuous (d N : ℕ) (hd : 8 ≤ d) (hN : 0 < N) (M : ℕ) :
    ∃ u : ℕ, M < u ∧ 6*d ∣ u ∧ N^2 ∣ u ∧ Requested d ((d-1)*u/3) := by
  obtain ⟨U,H⟩ := paper_u d hd
  let u := 6*d*N^2*(U+M+1)
  have h : U+M+1 ≤ u := Nat.le_mul_of_pos_left _ (by positivity)
  have dv : 6*d ∣ u := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨u,by omega,dv,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,(H u (by omega) dv).2⟩

open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}
abbrev Ground (k : ℕ) (I : Type) := Unit ⊕ Fin k × I

def forbidden (R : I → I → Prop) {k : ℕ} : Ground k I → Ground k I → Prop
| .inr (i,x), .inr (j,y) => i = j ∧ R x y
| _,_ => False

/-- Exact pair counts on the canonical vertex set with k missing copies
and one extra point, for every sufficiently large k. -/
theorem explicit_copies (hd : 3 ≤ d) (hp : 0 < Fintype.card I) (hw : d*(d-1) ∣ Fintype.card I)
    (R : I → I → Prop)
    (ir : ∀ x y, R x y → x ≠ y) (sy : ∀ x y, R x y → R y x)
    (deg : ∀ x, d-1 ∣ (univ.filter (R x)).card)
    (count : d*(d-1) ∣ ∑ x, (univ.filter (R x)).card) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ F : Finset (Finset (Ground k I)),
    (∀ b ∈ F, b.card = d) ∧ ∀ x y, x ≠ y →
      (F.filter (fun b => x ∈ b ∧ y ∈ b)).card = if forbidden R x y then 0 else 1 := by
  have h : Residue.Admissible d R := ⟨ir,sy,by simpa [hits.eq_card] using deg,
    by simpa [hits.eq_card] using count⟩
  obtain ⟨N, large⟩ := all_large_copies hd hp hw h
  refine ⟨N,?_⟩
  intro k hk
  obtain ⟨J,_,num,pack⟩ := (large (k * Fintype.card I)
    (hk.trans (Nat.le_mul_of_pos_right k hp)) (dvd_mul_left _ _)).canonical
  rw [Fintype.card_prod] at num
  let r := Fintype.equivFinOfCardEq (Nat.eq_of_mul_eq_mul_right hp num)
  let e := Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodCongr r (Equiv.refl I))
  have cover : Has d (fun x y : Ground k I => x ≠ y ∧ ¬ forbidden R x y) := by
    apply pack.transfer e
    rintro (a|⟨i,a⟩) (b|⟨j,b⟩) <;>
      simp [e,cap,forbidden,copies,ne_eq,r.injective.eq_iff]
  obtain ⟨F,uniform,pairs⟩ := cover
  refine ⟨F,uniform.size,?_⟩
  intro x y ne
  split
  · rename_i bad
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb,hx,hy⟩ := mem_filter.mp hb
    exact ((pairs x y).mp ⟨ne,b,hb,hx,hy⟩).2 bad
  · rename_i ok
    obtain ⟨_,b,hb,hx,hy⟩ := (pairs x y).mpr ⟨ne,ok⟩
    apply Finset.card_eq_one.mpr
    refine ⟨b,?_⟩
    ext c
    rw [mem_filter,mem_singleton]
    exact ⟨fun hc => uniform.linear ne hc.1 hb hc.2.1 hc.2.2 hx hy,
      by rintro rfl; exact ⟨hb,hx,hy⟩⟩

end
end TorsionRealization.Design.Cover
