import ExampleTernaryTriangles

/-! # The actual blocks and their diagonal incidence counts -/
namespace TorsionRealization.TwelveTernary
open Finset Graph Matrix
open scoped Classical
noncomputable section

def slot (p : Point) : Slot → Vertex
  | none => tip p
  | some a => edge p (p+a)

def atRow (p : Point) (k : Row) := (localRow k).image (slot p)

abbrev Upper := (Point × Row) ⊕ Triangle

def block : Upper → Finset Vertex
  | .inl (p,k) => atRow p k
  | .inr T => T.val

def base : Stars 12 Point Vertex := stars (by decide) (ZMod.card _)
def C : Matrix Upper Vertex ℤ := incidence (fun b i => i ∈ block b)

lemma slot_injective (p : Point) : Function.Injective (slot p) := by
  rintro (_|a) (_|b) h
  · rfl
  · contradiction
  · contradiction
  exact congrArg some (add_left_cancel (edge_inj p h))

lemma slot_fan (p : Point) (a : Slot) : slot p a ∈ fan p := by
  cases a <;> simp [slot]

lemma edge_slot (p q : Point) : slot p (some (q-p)) = edge p q := by
  rw [slot,add_sub_cancel]

lemma slot_exists {p : Point} {i} (hi : i ∈ fan p) : ∃ a, slot p a = i := by
  simp only [fan,mem_insert,mem_image,mem_univ,true_and] at hi
  rcases hi with rfl|⟨q,rfl⟩
  · exact ⟨none,rfl⟩
  exact ⟨_,edge_slot p q⟩

lemma local_mem {p k a} : slot p a ∈ atRow p k ↔ a ∈ localRow k := by
  simp [atRow,(slot_injective p).eq_iff]

lemma atRow_subset (p k) : atRow p k ⊆ fan p := by
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  exact slot_fan _ _

lemma block_nonempty (u : Upper) : (block u).Nonempty := by
  rcases u with ⟨p,k⟩ | T
  · exact (nonempty k).image (slot p)
  · obtain ⟨x,y,z,h,e⟩ := T.property
    rw [block,e]
    exact insert_nonempty _ _

lemma split_rows (R : Finset Vertex → Prop) :
    hits (fun u => R (block u)) =
      (∑ p, hits fun k => R (atRow p k)) + hits (fun T : Triangle => R T.val) := by
  rw [hits.plus]
  exact congrArg (· + hits (fun T : Triangle => R T.val))
    (Fintype.sum_prod_type (fun x : Point × Row => if R (atRow x.1 x.2) then (1 : ℕ) else 0))

lemma local_count (p a) : hits (fun k => slot p a ∈ atRow p k) = degree a := by
  rw [hits.congr (q := fun k => a ∈ localRow k) (fun _ => local_mem),hits.eq_card]
  rfl

lemma local_edge (p q : Point) :
    hits (fun k => edge p q ∈ atRow p k) = degree (some (q-p)) := by
  rw [← local_count p,edge_slot]

lemma local_off {i p} (hi : i ∉ fan p) : hits (fun k => i ∈ atRow p k) = 0 :=
  hits.eq_zero.mpr fun _ k => hi (atRow_subset _ _ k)

lemma tip_hits (p : Point) : hits (fun u => tip p ∈ block u) = 13 := by
  rw [split_rows (fun b => tip p ∈ b),hits.eq_zero.mpr (fun T => no_tip T p), add_zero,
    sum_eq_single_of_mem p (mem_univ p) (fun q _ ne => local_off (by simpa using ne))]
  exact (local_count p none).trans tip_count

lemma loop_hits (p : Point) : hits (fun u => edge p p ∈ block u) = 13 := by
  rw [split_rows (fun b => edge p p ∈ b), hits.eq_zero.mpr (fun T => no_loop T p), add_zero,
    sum_eq_single_of_mem p (mem_univ p) (fun q _ ne => local_off (by simpa using ne)),
    local_edge,sub_self,loop_count]

lemma edge_hits {p q : Point} (ne : p ≠ q) : hits (fun u => edge p q ∈ block u) = 14 := by
  rw [split_rows (fun b => edge p q ∈ b), triangle_count,← sum_subset (subset_univ ({p,q} : Finset Point)),
    sum_pair ne, local_edge,swap p q,local_edge, ← neg_sub q p]
  · exact edge_count _ (sub_ne_zero.mpr ne.symm)
  · intro x _ hx
    exact local_off (by simpa using hx)

lemma row_total (i : Vertex) : hits (fun u => i ∈ block u) = 12 + base.deg i := by
  refine cases_line i (C := fun v => hits (fun u => v ∈ block u) = 12 + base.deg v) ?_ ?_
  · intro p q
    by_cases h : p = q
    · subst q
      rw [loop_hits,base,edge_deg]
      simp
    rw [edge_hits h,base,edge_deg_ne _ _ h]
  · intro p
    rw [tip_hits,base,tip_deg]

end
end TorsionRealization.TwelveTernary
