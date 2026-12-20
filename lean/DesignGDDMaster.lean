import DesignGDDSeed

/-!
# The truncated transversal master design

Retain all points in `d` columns of a transversal design and any subset
of the remaining column. Same-column pairs belong to a column block.
Every other pair belongs to its unique transversal, of size `d` or
`d+1` according to whether the last point survives.
-/

noncomputable section
namespace TorsionRealization.Design.GDD
open Finset
open scoped Classical

variable {d b s g : ℕ} {A : Type} [Fintype A]

/-- The truncated column is indexed by zero. -/
def active (d : ℕ) (S : Finset A) : Finset (Fin (d+1) × A) :=
  univ.filter fun x => x.1 ≠ 0 ∨ x.2 ∈ S

@[simp] theorem mem_active {x : Fin (d+1) × A} {S : Finset A} :
    x ∈ active d S ↔ x.1 ≠ 0 ∨ x.2 ∈ S := by simp [active]

theorem active_card (d : ℕ) (S : Finset A) :
    (active d S).card = d * Fintype.card A + S.card := by
  have he : active d S =
      ((univ.erase (0 : Fin (d+1))) ×ˢ (univ : Finset A)) ∪ ({0} ×ˢ S) := by
    ext x
    simp only [mem_active,mem_union,mem_product,mem_erase,mem_univ,mem_singleton]
    tauto
  have hd : Disjoint ((univ.erase (0 : Fin (d+1))) ×ˢ (univ : Finset A)) ({0} ×ˢ S) := by
    apply disjoint_left.mpr
    exact fun _ hx hy =>
      (mem_erase.mp (mem_product.mp hx).1).1 (mem_singleton.mp (mem_product.mp hy).1)
  rw [he,card_union_of_disjoint hd,card_product,card_product,card_singleton,one_mul,
    card_erase_of_mem (mem_univ _),Finset.card_fin,Nat.succ_sub_one,card_univ]

def master (C : Code (Fin (d+1)) 2 A) (S : Finset A) :
    Fin (d+1) ⊕ (Fin 2 → A) → Finset (active d S)
  | .inl i => univ.filter fun x => x.val.1 = i
  | .inr f => univ.filter fun x => C.run f x.val.1 = x.val.2

variable (C : Code (Fin (d+1)) 2 A) (S : Finset A)

@[simp] theorem mem_group {x : active d S} {i} :
    x ∈ master C S (.inl i) ↔ x.val.1 = i := by simp [master]

@[simp] theorem mem_trans {x : active d S} {f} :
    x ∈ master C S (.inr f) ↔ C.run f x.val.1 = x.val.2 := by simp [master]

theorem group_card (i : Fin (d+1)) :
    (master C S (.inl i)).card = if i = 0 then S.card else Fintype.card A := by
  have he : (master C S (.inl i)).card = (univ.filter fun a => i ≠ 0 ∨ a ∈ S).card := by
    apply card_bij (fun x _ => x.val.2)
    · intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [← (mem_group _ _).mp hx]
      exact mem_active.mp x.property
    · intro x hx y hy he
      exact Subtype.ext (Prod.ext (((mem_group _ _).mp hx).trans ((mem_group _ _).mp hy).symm) he)
    · intro a ha
      exact ⟨⟨(i,a),mem_active.mpr (mem_filter.mp ha).2⟩,(mem_group _ _).mpr rfl,rfl⟩
  rw [he]
  split <;> rename_i h <;> simp [h]

theorem trans_card (f : Fin 2 → A) :
    (master C S (.inr f)).card = if C.run f 0 ∈ S then d+1 else d := by
  have he : (master C S (.inr f)).card =
      (univ.filter fun i => i ≠ 0 ∨ C.run f i ∈ S).card := by
    apply card_bij (fun x _ => x.val.1)
    · intro x hx
      rw [mem_filter,(mem_trans _ _).mp hx]
      exact ⟨mem_univ _,mem_active.mp x.property⟩
    · intro x hx y hy he
      exact Subtype.ext (Prod.ext he
        (((mem_trans _ _).mp hx).symm.trans ((congrArg _ he).trans ((mem_trans _ _).mp hy))))
    · intro i hi
      exact ⟨⟨(i,C.run f i),mem_active.mpr (mem_filter.mp hi).2⟩,(mem_trans _ _).mpr rfl,rfl⟩
  rw [he]
  split
  · rename_i h
    rw [filter_true_of_mem,Finset.card_fin]
    intro i _
    by_cases hi : i = 0
    · exact Or.inr (hi.symm ▸ h)
    · exact Or.inl hi
  · rename_i h
    have he' : (univ.filter fun i => i ≠ 0 ∨ C.run f i ∈ S) = univ.erase (0 : Fin (d+1)) := by
      ext i
      by_cases hi : i = 0 <;> simp [hi,h]
    rw [he',card_erase_of_mem (mem_univ _),Finset.card_fin,Nat.succ_sub_one]

theorem master_pairs (x y : active d S) (h : x ≠ y) :
    ∃! u, x ∈ master C S u ∧ y ∈ master C S u := by
  by_cases he : x.val.1 = y.val.1
  · refine ⟨.inl y.val.1,⟨(mem_group _ _).mpr he,(mem_group _ _).mpr rfl⟩,?_⟩
    rintro (i|f) ⟨hx,hy⟩
    · exact congrArg Sum.inl ((mem_group _ _).mp hy).symm
    · have h' := (mem_trans _ _).mp hx
      rw [he,(mem_trans _ _).mp hy] at h'
      exact False.elim (h (Subtype.ext (Prod.ext he h'.symm)))
  · obtain ⟨f,⟨hx,hy⟩,hu⟩ := C.pair he x.val.2 y.val.2
    refine ⟨.inr f,⟨(mem_trans _ _).mpr hx,(mem_trans _ _).mpr hy⟩,?_⟩
    rintro (i|g) ⟨hi,hj⟩
    · exact False.elim (he (((mem_group _ _).mp hi).trans ((mem_group _ _).mp hj).symm))
    · exact congrArg Sum.inr (hu g ⟨(mem_trans _ _).mp hi,(mem_trans _ _).mp hj⟩)

/-- The recursive step. Each of the four possible master block sizes
has a uniform design on its inflated groups. -/
theorem combine (hs : 0 < s) (hdiv : factor (d+1) ∣ s) (hb : b ≤ s)
    (h₁ : Uniform d d g) (h₂ : Uniform d (d+1) g) (h₃ : Uniform d s g)
    (h₄ : Uniform d b g) : Uniform d (d*s+b) g := by
  obtain ⟨A,f,_,ha,⟨C⟩⟩ := alphabet (Fin (d+1)) 2 hs (by simpa using hdiv)
  have hex : ((univ : Finset A).powersetCard b).Nonempty :=
    card_pos.mp (by rw [card_powersetCard,card_univ,ha]; exact Nat.choose_pos hb)
  obtain ⟨S,hS⟩ := hex
  have hcard := (mem_powersetCard.mp hS).2
  have hf : ∀ u, Uniform d (master C S u).card g := by
    rintro (i|x)
    · rw [group_card,hcard,ha]
      split <;> assumption
    · rw [trans_card]
      split <;> assumption
  simpa only [Fintype.card_coe,active_card,ha,hcard] using
    fill _ (master_pairs C S) hf

end TorsionRealization.Design.GDD
