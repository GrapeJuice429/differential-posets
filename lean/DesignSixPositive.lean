import DesignFullScale

/-!
# The positive graph in the six-point construction

Each unit of the missing graph has two rectangular arrays and as many
isolated points as one array has cells. The one extra point remains
outside the arrays.
-/
namespace TorsionRealization.Design.Six
open Function Finset
open scoped Classical
noncomputable section

abbrev Pos (d : ℕ) := Cell d ⊕ (Bool × Cell d)
def islands (d : ℕ) : Pos d → Pos d → Prop
  | .inr v,.inr w => copies Bool Grid.hole v w
  | _,_ => False

variable {d x : ℕ}

lemma islands_sep (a b : Pos d) (h : islands d a b) : a ≠ b := by
  rcases a with a|⟨i,a⟩ <;> rcases b with b|⟨j,b⟩ <;> try contradiction
  exact fun e => h.2.1 (Prod.mk.inj (Sum.inr.inj e)).2

lemma islands_sym (a b : Pos d) (h : islands d a b) : islands d b a := by
  rcases a with a|⟨i,a⟩ <;> rcases b with b|⟨j,b⟩ <;> try contradiction
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.imp Eq.symm Eq.symm⟩

def island_count (d : ℕ) : Pos d → ℕ
  | .inl _ => 0
  | .inr _ => 3*(d-1)

lemma islands_count (hd : 3 ≤ d) (a : Pos d) : hits (islands d a) = island_count d a := by
  rw [hits.plus,hits.eq_zero.mpr (by intro i; cases a <;> simp [islands]),zero_add]
  rcases a with a|⟨i,r,c⟩
  · rw [hits.eq_zero.mpr (by intro i; simp [islands])]
    rfl
  rw [hits_prod]
  have eq (j : Bool) : hits (fun v => islands d (.inr (i,r,c)) (.inr (j,v))) =
      if i=j then 3*(d-1) else 0 := by
    by_cases h : i=j
    · subst j
      simp only [islands,copies,true_and,if_true]
      rw [← Grid.rel, ← Ports.degree_neighbors Grid.simple,Grid.degree,
        Fintype.card_fin,Fintype.card_fin]
      omega
    rw [if_neg h,hits.eq_zero]
    exact fun _ hv => h hv.1
  simp_rw [eq]
  rw [Fintype.sum_ite_eq]
  rfl

lemma islands_degree (hd : 3 ≤ d) (a : Pos d) : d-1 ∣ hits (islands d a) := by
  rw [islands_count hd]
  cases a
  · exact dvd_zero _
  exact dvd_mul_left _ 3

def gridIn (d : ℕ) (J : Type) : (J × Bool) × Cell d ↪ J × Pos d :=
  ⟨fun p => (p.1.1,.inr (p.1.2,p.2)),by
    rintro ⟨⟨i,b⟩,a⟩ ⟨⟨j,c⟩,z⟩ e
    simp only [Prod.mk.injEq,Sum.inr.injEq] at e ⊢
    exact ⟨⟨e.1,e.2.1⟩,e.2.2⟩⟩

lemma islands_iff {J V : Type} (e : J × Pos d ↪ V) (v w : V) :
    along e (copies J (islands d)) v w ↔
      along ((gridIn d J).trans e) (copies (J × Bool) Grid.hole) v w := by
  constructor
  · rintro ⟨⟨i,a|⟨b,a⟩⟩,⟨j,z|⟨c,z⟩⟩,rfl,rfl,h,g⟩ <;> try contradiction
    exact ⟨((i,b),a),((j,c),z),rfl,rfl,Prod.ext h g.1,g.2⟩
  rintro ⟨⟨⟨i,b⟩,a⟩,⟨⟨j,c⟩,z⟩,rfl,rfl,h,g⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (i,b) = (j,c) from h)
  exact ⟨(i,.inr (b,a)),(i,.inr (b,z)),rfl,rfl,rfl,rfl,g⟩

theorem positive (h : FullCovered d (3*x) (islands d)) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card (J × Cell d) = 2*x ∧
      Has d (fun a b => a ≠ b ∧ ¬ withheld d x J a b) := by
  obtain ⟨V,J,_,_,e,hv,hj,h⟩ := h
  let K := J × Bool
  have ck : Fintype.card (K × Cell d) = 2*x := by
    rw [Fintype.card_sum,Fintype.card_prod Bool (Cell d),Fintype.card_bool,mul_add,mul_left_comm (Fintype.card J) 2] at hj
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card J),
      mul_assoc]
    omega
  let f : K × Cell d ↪ Fin (x+1) ⊕ (K × Cell d) := .inr
  have a : Has d (puncture ((gridIn d J).trans e) (copies K Grid.hole)) :=
    h.mono_eq (fun v w => and_congr Iff.rfl (not_congr (islands_iff e v w)))
  have b := transfer_holes a f (by rw [hv,Fintype.card_sum,Fintype.card_fin,ck]; omega)
  refine ⟨K,inferInstance,ck,b.mono_eq ?_⟩
  intro v w
  apply and_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨i,j,rfl,rfl,h⟩
    exact h
  rcases v with v|v <;> rcases w with w|w <;> intro hw <;> try contradiction
  exact ⟨v,w,rfl,rfl,hw⟩

end
end TorsionRealization.Design.Six
