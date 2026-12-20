import DesignFullScale

/-!
# Rectangles of heights 2 and 2d in the negative graph

In both kinds of rectangle the row length is d-1. The column key
consists of the rectangle index and the position within the row.
-/
namespace TorsionRealization.Design.Six
open Function Finset
open scoped Classical
noncomputable section

variable {U W C : Type} (k : U → W)
def column (p : U × C) := (k p.1,p.2)

def cross (p q : U × C) := p ≠ q ∧ (p.1 = q.1 ∨ column k p = column k q)

lemma cross_sym (p q : U × C) (h : cross k p q) : cross k q p :=
  ⟨h.1.symm,h.2.imp Eq.symm Eq.symm⟩

lemma cross_degree [Fintype U] [Fintype C] (u : U) (c : C) :
    hits (cross k (u,c)) = Fintype.card C - 1 +
      hits (fun v => u ≠ v ∧ k u = k v) := by
  rw [hits_prod]
  have e (v : U) : hits (fun z => cross k (u,c) (v,z)) =
      (if u=v then Fintype.card C - 1 else 0) +
      @ite ℕ (u ≠ v ∧ k u = k v) (Classical.propDecidable _) 1 0 := by
    by_cases h : u=v
    · subst v
      simpa [cross] using hits_off c
    rw [if_neg h,zero_add]
    by_cases e : k u = k v
    · rw [if_pos ⟨h,e⟩,hits.eq_one]
      exact ⟨c,by simp [cross,column,h,e],fun z eq => (congrArg Prod.snd
        (eq.2.resolve_left h)).symm⟩
    rw [if_neg (fun q => e q.2),hits.eq_zero]
    exact fun z eq => e (congrArg Prod.fst (eq.2.resolve_left h))
  simp_rw [e]
  rw [sum_add_distrib,Fintype.sum_ite_eq]
  rfl

abbrev Rows (d : ℕ) := (Fin (2*d) × Bool) ⊕ Fin (2*d)
abbrev Patch (d : ℕ) := Rows d × Fin (d-1)

def sectionOf (d : ℕ) : Rows d → Option (Fin (2*d)) :=
  Sum.elim (some ∘ Prod.fst) (fun _ => none)

def gaps (d : ℕ) : Patch d → Patch d → Prop := cross (sectionOf d)

variable {d : ℕ}

def gap_count (d : ℕ) : Rows d → ℕ
  | .inl _ => d-1
  | .inr _ => 3*(d-1)

lemma gaps_count (hd : 3 ≤ d) (a : Patch d) : hits (gaps d a) = gap_count d a.1 := by
  obtain ⟨p,c⟩ := a
  rw [gaps,cross_degree,hits.plus,Fintype.card_fin]
  rcases p with ⟨r,b⟩|r
  · have one : hits (fun z : Fin (2*d) × Bool => (r,b) ≠ z ∧ r = z.1) = 1 := by
      refine hits.eq_one.mpr ⟨(r,!b),by cases b <;> simp,?_⟩
      rintro ⟨s,a⟩ ⟨h,e⟩
      change r=s at e
      subst s
      cases a <;> cases b <;> simp_all
    simp only [ne_eq,Sum.inl.injEq,sectionOf,Sum.elim_inl,Function.comp_apply,
      Option.some.injEq,Sum.elim_inr,reduceCtorEq,and_false]
    rw [one,hits.eq_zero.mpr (by intro z; simp)]
    change _ = d-1
    omega
  rw [hits.eq_zero.mpr (by intro z; simp [sectionOf]),zero_add]
  simp only [Sum.inr.injEq,ne_eq,sectionOf,Sum.elim_inr,and_true]
  rw [hits_off,Fintype.card_fin]
  change _ = 3*(d-1)
  omega

lemma gaps_degree (hd : 3 ≤ d) (a : Patch d) : d-1 ∣ hits (gaps d a) := by
  rw [gaps_count hd]
  rcases a with ⟨a|a,c⟩
  · exact dvd_refl _
  exact dvd_mul_left _ 3

lemma patch_size (d : ℕ) : Fintype.card (Patch d) = 3 * Fintype.card (Cell d) := by
  simp only [Patch,Rows,Cell,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool]
  ring

end
end TorsionRealization.Design.Six
