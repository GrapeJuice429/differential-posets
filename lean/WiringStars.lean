import BlocksEdges

/-!
# Stars with distinguished singletons and triples

Within each group, replace the mutual edges by one common vertex and
private vertices filling out the stars. Between groups keep the usual
edges. The common vertex is a second private vertex in singleton groups.
-/
namespace TorsionRealization.Wiring
open Finset Graph
open scoped Classical
noncomputable section
variable {P S U : Type} (κ : U → S)

/-- For a pair in the same group use a private vertex, otherwise an
unordered pair. Pairs on the diagonal are always private. -/
def key (u v : U) : (U × U) ⊕ Sym2 U :=
  if κ u = κ v then .inl (u,v) else .inr s(u,v)

abbrev Link := Set.range (fun a : U × U => key κ a.1 a.2)
abbrev Vtx (P : Type) := Line P ⊕ ((P × U) ⊕ (S ⊕ Link κ))

def link (u v : U) : Link κ := ⟨key κ u v,(u,v),rfl⟩

lemma links {u v x y : U} :
    link κ u v = link κ x y ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x ∧ κ u ≠ κ v) := by
  rw [Subtype.ext_iff]
  change key κ u v = key κ x y ↔ _
  unfold key
  split_ifs with h t t
  · simp [h]
  · simp only [h,ne_eq,not_true_eq_false,and_false,or_false,false_iff]
    rintro ⟨rfl,rfl⟩
    contradiction
  · simp only [false_iff]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl,_⟩)
    · contradiction
    exact h t.symm
  · simp [h,and_comm]

lemma link_inj (u : U) : Function.Injective (link κ u) := by
  intro v y e
  exact (links κ |>.mp e).elim And.right fun h => h.2.1.trans h.1

lemma left_inj (p : P) : Function.Injective (fun u : U => (p,u)) :=
  fun _ _ h => congrArg Prod.snd h

lemma right_inj (u : U) : Function.Injective (fun p : P => (p,u)) :=
  fun _ _ h => congrArg Prod.fst h

variable [Fintype P] [Fintype U]

def star : P ⊕ U → Finset (Vtx κ P)
  | .inl p => (fan p).disjSum ((univ.image fun u => (p,u)).disjSum ∅)
  | .inr u => (∅ : Finset (Line P)).disjSum ((univ.image fun p => (p,u)).disjSum
      (({κ u} : Finset S).disjSum (univ.image (link κ u))))

@[simp] lemma left_mem {p : P} {v : Line P} :
    Sum.inl v ∈ star κ (.inl p) ↔ v ∈ fan p := by simp [star]

@[simp] lemma left_out {u : U} {v : Line P} :
    Sum.inl v ∉ star κ (.inr u) := by simp [star]

@[simp] lemma left_cross {p q : P} {u : U} :
    Sum.inr (.inl (q,u)) ∈ star κ (.inl p) ↔ p = q := by simp [star]

@[simp] lemma right_cross {p : P} {u v : U} :
    Sum.inr (.inl (p,v)) ∈ star κ (.inr u) ↔ u = v := by simp [star]

@[simp] lemma right_out {p : P} {v : S ⊕ Link κ} :
    Sum.inr (.inr v) ∉ star κ (.inl p) := by simp [star]

@[simp] lemma hub_mem {u : U} {s : S} :
    Sum.inr (.inr (.inl s)) ∈ star κ (P := P) (.inr u) ↔ s = κ u := by simp [star]

@[simp] lemma link_mem {u v x : U} :
    Sum.inr (.inr (.inr (link κ u v))) ∈ star κ (P := P) (.inr x) ↔
      x = u ∨ x = v ∧ κ u ≠ κ v := by
  simp only [star,inr_mem_disjSum,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨y,e⟩
    rcases (links κ).mp e.symm with h|h
    · exact Or.inl h.1.symm
    · exact Or.inr ⟨h.2.1.symm,h.2.2⟩
  · rintro (rfl|⟨rfl,h⟩)
    · exact ⟨v,rfl⟩
    exact ⟨u,((links κ).mpr (Or.inr ⟨rfl,rfl,h⟩)).symm⟩

lemma size (i : P ⊕ U) : (star κ i).card = Fintype.card P + Fintype.card U + 1 := by
  rcases i with p|u
  · rw [star,card_disjSum,card_disjSum, Graph.size,
      card_image_of_injective _ (left_inj p),card_univ,card_empty]
    omega
  rw [star,card_disjSum,card_disjSum,card_disjSum,card_empty,card_singleton,
    card_image_of_injective _ (right_inj u),card_image_of_injective _ (link_inj κ u),
    card_univ,card_univ]
  omega

lemma sum_left {M : Type} [AddCommMonoid M] (p : P) (f : Vtx κ P → M) :
    ∑ v ∈ star κ (.inl p), f v =
      (∑ v ∈ fan p, f (.inl v)) + ∑ u, f (.inr (.inl (p,u))) := by
  rw [star,sum_disjSum,sum_disjSum,sum_empty,add_zero,sum_image (left_inj p).injOn]

lemma sum_right {M : Type} [AddCommMonoid M] (u : U) (f : Vtx κ P → M) :
    ∑ v ∈ star κ (.inr u), f v =
      (∑ p, f (.inr (.inl (p,u)))) +
        (f (.inr (.inr (.inl (κ u)))) + ∑ y, f (.inr (.inr (.inr (link κ u y))))) := by
  rw [star,sum_disjSum,sum_disjSum,sum_disjSum,sum_empty,zero_add,sum_singleton,
    sum_image (right_inj u).injOn, sum_image (link_inj κ u).injOn]

end
end TorsionRealization.Wiring
