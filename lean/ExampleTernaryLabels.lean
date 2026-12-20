import ExampleTernaryPrefix
import SmallGroup

/-!
# The ternary indicator on the upper presentation

The alternating choice of sign agrees at the two ends of every edge.
The three edges of a triangle have the same label. These checks give a
surjection to the cyclic group of order three.
-/
namespace TorsionRealization.TwelveTernary
open Finset Graph Matrix
open scoped Classical
noncomputable section

def label : Vertex → ZMod 3 := Sum.elim
  (Sym2.lift ⟨fun p q => sign p * coeff (some (q-p)), labels_match⟩) (fun _ => 0)

@[simp] lemma label_tip (p) : label (tip p) = 0 := rfl
lemma label_edge (p q) : label (edge p q) = sign p * coeff (some (q-p)) := rfl
lemma label_slot (p i) : label (slot p i) = sign p * coeff i := by
  cases i with
  | none => rw [slot,label_tip,show coeff none = 0 from rfl,mul_zero]
  | some x => rw [slot,label_edge,add_sub_cancel_left]

lemma label_surjective : Function.Surjective label := by
  intro z
  rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1) z with rfl|rfl|rfl
  · exact ⟨tip 0,rfl⟩
  · exact ⟨edge 0 1,by rw [label_edge]; decide⟩
  exact ⟨edge 0 6,by rw [label_edge]; decide⟩

lemma flag.equal {p q r} (h : flag p q r) : label (edge p q) = label (edge p r) := by
  rw [label_edge,label_edge,coeff_gap _ _ h]

lemma triangle_valid (T : Triangle) : ∑ i ∈ T.val, label i = 0 := by
  obtain ⟨x,y,z,h,e⟩ := T.property
  rw [e]
  have same (i) (hi : i ∈ tri x y z) : label i = label (edge x y) := by
    simp only [tri,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rfl
    · exact h.equal.symm
    · exact h.turn.equal.symm.trans (congrArg label (swap _ _))
  rw [sum_congr rfl same,sum_const,h.card,nsmul_eq_mul, ZMod.natCast_self,zero_mul]

lemma local_valid (p k) : ∑ i ∈ atRow p k, label i = 0 := by
  rw [atRow,sum_image (slot_injective p).injOn]
  simp_rw [label_slot]
  rw [← mul_sum,coeff_local,mul_zero]

lemma rel_iff {A : Type*} [AddCommGroup A] (a : Vertex → A) :
    Presentation.Rel C a ↔ ∀ u, ∑ i ∈ block u, a i = 0 := by
  have eq (u) : (∑ i, C u i • a i) = ∑ i ∈ block u, a i := by
    have e : univ.filter (· ∈ block u) = block u := by ext; simp
    conv => rhs; rw [← e,sum_filter]
    simp [C,incidence,ite_smul]
  unfold Presentation.Rel
  simp_rw [eq]

theorem valid : Presentation.Rel C label := by
  rw [rel_iff]
  rintro (⟨p,k⟩|T)
  · exact local_valid p k
  exact triangle_valid T

lemma on_edges {p q} : label (edge p q) ≠ 0 ↔ p ≠ q := by
  rw [label_edge]
  exact (by decide : ∀ p q, sign p * coeff (some (q-p)) ≠ 0 ↔ p ≠ q) p q

theorem label_weight : (Small.active label).card = 66 := by
  have degree (i : Vertex) : base.deg i = 1 + if label i ≠ 0 then 1 else 0 := by
    refine cases_line i (C := fun v => base.deg v = 1 + if label v ≠ 0 then 1 else 0) ?_ ?_
    · intro p q
      rw [base,edge_deg]
      simp only [on_edges]
      by_cases ne : p = q
      · simp [ne]
      simp [ne]
    · intro p
      simp [base,tip_deg]
  have e := Layout.degree_total base
  simp_rw [degree] at e
  rw [sum_add_distrib,sum_const,card_univ,vertex_count,smul_eq_mul, ← card_filter] at e
  have ea : univ.filter (fun i => label i ≠ 0) = Small.active label := by ext; simp
  rw [ea] at e
  omega

end
end TorsionRealization.TwelveTernary
