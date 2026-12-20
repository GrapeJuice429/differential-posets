import ExampleTernaryLabels

/-!
# Computing the ternary presentation integrally

After deletion of the private slots, every positive slot has a pair
relation with offset 7, and every negative slot with offset 2. The
triple of offsets 1,3,4 gives exponent three. Consecutive centers must
have opposite signs. These relations give an inverse to the indicator.
-/
namespace TorsionRealization.TwelveTernary
open Finset Graph Matrix
open scoped Classical
noncomputable section

def coreRow (k : Row) := (localRow k).filter (fun a => coeff a ≠ 0)

lemma positives : ∀ i, coeff i = 1 → i ≠ some 7 ∧ ∃ k, coreRow k = {i,some 7} := by
  decide

lemma negatives : ∀ i, coeff i = -1 → some 2 ≠ i ∧ ∃ k, coreRow k = {some 2,i} := by
  decide

variable {G : Type} [AddCommGroup G]

lemma local_factor (b : Slot → G) (h : ∀ k, ∑ i ∈ localRow k, b i = 0) :
    ∃ g : ZMod 3 →+ G, ∀ i, b i = g (coeff i) := by
  have loop : b (some 0) = 0 := by
    simpa only [show localRow 31 = {some 0} by decide,sum_singleton] using h 31
  have tip : b none = 0 := by
    simpa only [show localRow 32 = {none} by decide,sum_singleton] using h 32
  have zero (i) (hi : coeff i = 0) : b i = 0 := by
    rcases i with _|x
    · exact tip
    obtain rfl := not_not.mp (mt (coeff_nonzero x).mpr (not_not.mpr hi))
    exact loop
  have trimmed (k) : ∑ i ∈ coreRow k, b i = 0 := by
    rw [← h k]
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    exact zero i (by by_contra he; exact hn (mem_filter.mpr ⟨hi,he⟩))
  have pair (i) (hi : coeff i = 1) : b i + b (some 7) = 0 := by
    obtain ⟨ne,k,eq⟩ := positives _ hi
    simpa only [eq,sum_pair ne] using trimmed k
  have pos (i) (hi : coeff i = 1) : b i = b (some 1) :=
    add_right_cancel ((pair _ hi).trans (pair (some 1) (by decide)).symm)
  have neg (i) (hi : coeff i = -1) : b i = -b (some 1) := by
    obtain ⟨ne,k,eq⟩ := negatives _ hi
    have e := trimmed k
    rw [eq,sum_pair ne,pos (some 2) (by decide)] at e
    exact add_left_cancel (e.trans (add_neg_cancel _).symm)
  have ht : (3 : ℕ) • b (some 1) = 0 := by
    have e := trimmed 28
    have hp : ∀ i ∈ coreRow 28, coeff i = 1 := by decide
    rw [sum_congr rfl (fun i hi => pos _ (hp i hi)),sum_const,
      show (coreRow 28).card = 3 by decide] at e
    exact e
  refine ⟨Small.generate _ ht,?_⟩
  intro i
  rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1) (coeff i) with he|he|he
  · rw [he,map_zero,zero _ he]
  · rw [he,Small.generate_one,pos _ he]
  · rw [he,map_neg,Small.generate_one,neg _ he]

lemma factor (a : Vertex → G) (h : Presentation.Rel C a) :
    ∃ f : ZMod 3 →+ G, ∀ i, f (label i) = a i := by
  have loc (p : Point) (k) : ∑ i ∈ localRow k, a (slot p i) = 0 := by
    have e := (rel_iff a).mp h (.inl (p,k))
    rwa [block,atRow,sum_image (slot_injective _).injOn] at e
  choose g hg using fun p : Point => local_factor (a ∘ slot p) (loc p)
  have value (p q) : a (edge p q) = g p (coeff (some (q-p))) := by
    simpa only [Function.comp_apply,edge_slot] using hg p (some (q-p))
  have step (p : Point) : g (p+1) 1 = -(g p 1) := by
    have e := congrArg a (swap (p+1) p)
    rw [value,value,add_sub_cancel_left,show p - (p+1) = -1 by abel,
      show coeff (some (-1)) = -1 by decide,show coeff (some 1) = 1 by decide,map_neg] at e
    exact neg_eq_iff_eq_neg.mp e
  have start (n : ℕ) : g (n : Point) 1 = g 0 (sign (n : Point)) := by
    induction n with
    | zero => rw [Nat.cast_zero,show sign 0 = 1 by decide]
    | succ n ih => rw [Nat.cast_succ,step,sign_succ,map_neg,ih]
  have base_value (p : Point) : g p 1 = g 0 (sign p) := by
    simpa only [ZMod.natCast_zmod_val] using start p.val
  have all (p : Point) (x : ZMod 3) : g p x = g 0 (sign p * x) := by
    rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1) x with rfl|rfl|rfl
    · rw [mul_zero,map_zero,map_zero]
    · rw [mul_one,base_value]
    · rw [mul_neg,mul_one,map_neg,map_neg,base_value]
  refine ⟨g 0,?_⟩
  intro i
  refine cases_line i (C := fun v => g 0 (label v) = a v) ?_ ?_
  · intro p q
    rw [value,all p,label_edge]
  · intro p
    have e := hg p none
    rw [Function.comp_apply,slot,show coeff none = 0 from rfl,map_zero] at e
    rw [label_tip,map_zero,e]

theorem identify : ∃ e : Cok Cᵀ ≃+ ZMod 3, ∀ i, e (cls C i) = label i := by
  obtain ⟨f,hf⟩ := factor _ (Presentation.canonical C)
  exact Presentation.identify _ valid label_surjective f hf

end
end TorsionRealization.TwelveTernary
