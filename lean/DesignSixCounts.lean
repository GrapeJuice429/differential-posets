import DesignSix

/-!
# Degree and edge table of the two residual six-point graphs

An edge is counted once, in increasing order under a finite indexing.
The graphs are precisely the relations requested by SixInput.
-/
namespace TorsionRealization.Design.Six.Table
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {J : Type} [Fintype J] {d x : ℕ}

def edgeCount (R : V → V → Prop) :=
  ∑ a, hits (fun b => R a b ∧ Fintype.equivFin V a < Fintype.equivFin V b)

theorem twice_edges (R : V → V → Prop) (sep : ∀ a b, R a b → a ≠ b)
    (sym : ∀ a b, R a b → R b a) :
    2 * edgeCount R = ∑ a, hits (R a) := by
  rw [two_mul,edgeCount]
  unfold hits
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases ab : R a b
  · have ba := sym a b ab
    rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne (sep a b ab)) with h|h
    · simp [ab,ba,h,h.not_gt]
    simp [ab,ba,h,h.not_gt]
  have ba : ¬ R b a := fun h => ab (sym b a h)
  simp [ab,ba]

abbrev Plus (d x : ℕ) (J : Type) := Fin (x+1) ⊕ (J × Cell d)

def positive (d x : ℕ) (J : Type) (a b : Plus d x J) :=
  a ≠ b ∧ ¬withheld d x J a b

private lemma omitted (p : V → Prop) (a : V) (omitSelf : ¬p a) :
    hits (fun b => a ≠ b ∧ ¬p b) + hits p = Fintype.card V - 1 := by
  rw [← hits_off a]
  unfold hits
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases e : a = b
  · subst b
    simp [omitSelf]
  by_cases hb : p b <;> simp [e,hb]

private lemma complement (p : V → Prop) :
    hits p + hits (fun a => ¬p a) = Fintype.card V := by
  unfold hits
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : V, 1 := sum_congr rfl fun a _ => by by_cases ha : p a <;> simp [ha]
    _ = _ := by simp

lemma pos_left (mass : Fintype.card (J × Cell d) = 2*x) (i : Fin (x+1)) :
    hits (positive d x J (.inl i)) = 3*x := by
  have e : hits (withheld d x J (.inl i)) = 0 :=
    hits.eq_zero.mpr (withheld_outside d x J i)
  unfold positive
  have h := omitted _ (.inl i) (withheld_outside d x J i _)
  rw [e,add_zero,Fintype.card_sum,Fintype.card_fin,mass] at h
  exact h.trans (by omega)

lemma pos_right (hd : 3 ≤ d) (mass : Fintype.card (J × Cell d) = 2*x) (v : J × Cell d) :
    hits (positive d x J (.inr v)) + 3*(d-1) = 3*x := by
  rcases v with ⟨j,r,c⟩
  have p : hits (withheld d x J (.inr (j,r,c))) = 3*(d-1) := by
    rw [hits.plus,(hits.eq_zero (p := fun i => withheld d x J (.inr (j,r,c)) (.inl i))).mpr
      (fun _ => id),zero_add,hits_prod]
    have e (k : J) :
        hits (fun w => withheld d x J (.inr (j,r,c)) (.inr (k,w))) =
          if j=k then 3*(d-1) else 0 := by
      by_cases h : j=k
      · subst k
        simp only [withheld_grid,copies,true_and,if_true]
        rw [← Grid.rel,← Ports.degree_neighbors Grid.simple,Grid.degree,
          Fintype.card_fin,Fintype.card_fin]
        omega
      rw [if_neg h,hits.eq_zero]
      exact fun _ hw => h hw.1
    simp_rw [e]
    rw [Fintype.sum_ite_eq]
  have h := omitted (withheld d x J (.inr (j,r,c))) (.inr (j,r,c)) (fun g => g.2.1 rfl)
  rw [p,Fintype.card_sum,Fintype.card_fin,mass] at h
  exact h.trans (by omega)

lemma neg_left (mass : Fintype.card (J × Cell d) = x) (v : Fin (x+1) × Bool) :
    hits (negative d x J (.inl v)) = 3*x := by
  have h := complement (negative d x J (.inl v))
  have e : hits (fun w => ¬negative d x J (.inl v) w) = 2 := by
    rw [hits.plus,(hits.eq_zero (p := fun w => ¬negative d x J (.inl v) (.inr w))).mpr
      (fun _ g => g trivial),add_zero,hits_prod]
    have f (i : Fin (x+1)) :
        hits (fun b => ¬negative d x J (.inl v) (.inl (i,b))) = if v.1=i then 2 else 0 := by
      by_cases hi : v.1=i <;> simp [negative_pair,hi,hits]
    simp_rw [f]
    rw [Fintype.sum_ite_eq]
  rw [e,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mass] at h
  omega

lemma neg_right (hd : 3 ≤ d) (mass : Fintype.card (J × Cell d) = x) (v : J × Cell d) :
    hits (negative d x J (.inr v)) + 2*(d-1) = 3*x := by
  rcases v with ⟨j,r,c⟩
  have h := complement (negative d x J (.inr (j,r,c)))
  have e : hits (fun w => ¬negative d x J (.inr (j,r,c)) w) = 2*d := by
    rw [hits.plus,hits.eq_zero.mpr (fun _ g => g trivial),zero_add,hits_prod]
    have f (k : J) :
        hits (fun w => ¬negative d x J (.inr (j,r,c)) (.inr (k,w))) =
        if j=k then 2*d else 0 := by
      by_cases hj : j=k
      · subst k
        rw [if_pos rfl,hits_prod]
        have z (s : Fin (2*d)) :
            hits (fun t => ¬negative d x J (.inr (j,r,c)) (.inr (j,s,t))) = 1 := by
          simp only [negative_column,not_not,Prod.mk.injEq,true_and]
          exact hits.eq_one.mpr ⟨c,rfl,fun _ h => h.symm⟩
        simp [z]
      rw [if_neg hj,hits.eq_zero]
      exact fun _ hn => hn (fun g => hj (congrArg Prod.fst g))
    simp_rw [f]
    rw [Fintype.sum_ite_eq]
  rw [e,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mass] at h
  omega

private lemma sum_degrees {U W : Type} [Fintype U] [Fintype W]
    {m b c : ℕ} (R : U ⊕ W → U ⊕ W → Prop)
    (mass : Fintype.card W = m)
    (left : ∀ i, hits (R (.inl i)) = b)
    (right : ∀ i, hits (R (.inr i)) + c = b) :
    (∑ a, hits (R a)) + m*c = (Fintype.card U + m)*b := by
  have hc : m*c = ∑ _ : W, c := by simp [mass]
  rw [Fintype.sum_sum_type,hc,add_assoc,← sum_add_distrib]
  simp [left,right,mass,add_mul]

omit [Fintype J] in
private lemma pos_sym (a b : Plus d x J) (h : positive d x J a b) :
    positive d x J b a := by
  refine ⟨h.1.symm,fun e => h.2 ?_⟩
  rcases a with a|a <;> rcases b with b|b <;> try contradiction
  exact ⟨e.1.symm,e.2.1.symm,e.2.2.imp Eq.symm Eq.symm⟩

omit [Fintype J] in
private lemma neg_sep (a b : Minus d x J) (h : negative d x J a b) : a ≠ b := by
  rintro rfl
  cases a <;> exact h rfl

omit [Fintype J] in
private lemma neg_sym (a b : Minus d x J) (h : negative d x J a b) :
    negative d x J b a := by
  rcases a with a|a <;> rcases b with b|b <;> try trivial
  · exact Ne.symm h
  exact Ne.symm h

theorem pos_edges (hd : 3 ≤ d) (mass : Fintype.card (J × Cell d) = 2*x) :
    2 * edgeCount (positive d x J) = x * (9*x+9-6*d) := by
  rw [twice_edges _ (fun _ _ h => h.1) pos_sym,Nat.mul_sub]
  have e := sum_degrees (positive d x J) mass (pos_left mass) (pos_right hd mass)
  rw [Fintype.card_fin] at e
  have h : (∑ a, hits (positive d x J a)) + x * (6*d) = x * (9*x+9) := by
    have z : d - 1 + 1 = d := by omega
    nlinarith [congrArg (fun y => x * y) z]
  omega

theorem neg_edges (hd : 3 ≤ d) (mass : Fintype.card (J × Cell d) = x) :
    2 * edgeCount (negative d x J) = x * (9*x+8-2*d) := by
  rw [twice_edges _ neg_sep neg_sym,Nat.mul_sub]
  have e := sum_degrees (negative d x J) mass (neg_left mass) (neg_right hd mass)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at e
  have h : (∑ a, hits (negative d x J a)) + x * (2*d) = x * (9*x+8) := by
    have z : d - 1 + 1 = d := by omega
    nlinarith [congrArg (fun y => x * y) z]
  omega

private lemma edge_div {n m : ℕ} (dv : 2*d*(d-1) ∣ x) (e : 2*n = x*m) :
    d.choose 2 ∣ n := by
  rw [Nat.choose_two_right]
  have h : d * (d-1) ∣ 2*n := by
    rw [e]
    rw [mul_assoc] at dv
    exact dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans dv) _
  have g : 2 ∣ d * (d-1) := by
    rcases Nat.even_or_odd d with e | e
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp e) _
    have h' : Even (d-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at e; omega
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h') _
  simpa using Nat.div_dvd_div g h

theorem positive_divisible (hd : 3 ≤ d) (dv : 2*d*(d-1) ∣ x)
    (mass : Fintype.card (J × Cell d) = 2*x) :
    (∀ a, d-1 ∣ hits (positive d x J a)) ∧ d.choose 2 ∣ edgeCount (positive d x J) := by
  have h : d-1 ∣ 3*x := dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans dv) _
  refine ⟨?_,edge_div dv (pos_edges hd mass)⟩
  rintro (i|i)
  · rwa [pos_left mass]
  rw [← pos_right hd mass i] at h
  exact (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr h

theorem negative_divisible (hd : 3 ≤ d) (dv : 2*d*(d-1) ∣ x)
    (mass : Fintype.card (J × Cell d) = x) :
    (∀ a, d-1 ∣ hits (negative d x J a)) ∧ d.choose 2 ∣ edgeCount (negative d x J) := by
  have h : d-1 ∣ 3*x := dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans dv) _
  refine ⟨?_,edge_div dv (neg_edges hd mass)⟩
  rintro (i|i)
  · rwa [neg_left mass]
  rw [← neg_right hd mass i] at h
  exact (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr h

end
end TorsionRealization.Design.Six.Table
