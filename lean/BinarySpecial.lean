import BinaryScheme

/-!
# The two exceptional matching schemes for parameter twelve

For high points take three disjoint matchings between the two sets of
five. For selected low points take all four cross matchings of two
four-sets and a fifth matching of consecutive pairs within each side.
-/
namespace TorsionRealization.Binary
open Finset
open scoped Classical
noncomputable section

theorem permutation_scheme {A C : Type} [Fintype A] [Fintype C]
    {R : Finset (Finset A)} {f : C → A → A} {full : C → Prop} (h : Packing univ R)
    (involution : ∀ u x, f u (f u x) = x)
    (free : ∀ u x, x ≠ f u x)
    (injective : ∀ x u v, f u x = f v x → u = v)
    (single : ∀ u v, full u → full v → u = v)
    (internal : ∀ q ∈ R, ∀ i ∈ q, ∀ u, f u i ∈ q ↔ full u) :
    Scheme R univ (fun u i j => f u i = j) full := by
  refine ⟨h,?_,?_,?_,fun _ _ _ _ => single _ _,?_⟩
  · rintro u _ i _ rfl
    exact involution u i
  · intro u _ i
    exact ⟨_,⟨free u i,rfl⟩,fun _ e => e.2.symm⟩
  · intro u v _ _ i j _ e e'
    exact injective i _ _ (e.trans e'.symm)
  · rintro u _ q hq i _ hi _ rfl
    exact internal _ hq _ hi u

def highQuartets : Finset (Finset (Fin 10)) := {{0,1,2,3},{5,6,7,8}}

def highPartner (u : Fin 3) (i : Fin 10) : Fin 10 :=
  if i.val < 5 then ⟨5 + (i.val + u.val) % 5, by omega⟩ else ⟨(i.val - u.val) % 5, by omega⟩

def lowQuartets : Finset (Finset (Fin 8)) := {{0,1,2,3}}

def lowPartner (u : Fin 5) (i : Fin 8) : Fin 8 :=
  if u = 4 then (if i.val % 2 = 0 then i + 1 else i - 1)
  else if i.val < 4 then ⟨4 + (i.val + u.val) % 4, by omega⟩ else ⟨(i.val - u.val) % 4, by omega⟩

lemma high_scheme :
    Scheme highQuartets univ (fun u i j => highPartner u i = j) (fun _ => False) := by
  apply permutation_scheme (f := highPartner)
  · constructor
    · simp
    · intro q hq
      simp only [highQuartets, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> decide
    · intro q t hq ht i hi hi'
      simp only [highQuartets, mem_insert, mem_singleton] at hq ht
      rcases hq with rfl|rfl <;> rcases ht with rfl|rfl <;>
        simp only [mem_insert,mem_singleton] at hi hi' <;> first | rfl | omega
  · decide
  · decide
  · decide
  · simp
  · intro q hq
    simp only [highQuartets, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide

lemma low_scheme :
    Scheme lowQuartets univ (fun u i j => lowPartner u i = j) (fun u => u = 4) := by
  apply permutation_scheme (f := lowPartner)
  · constructor
    · simp
    · intro q hq
      obtain rfl := mem_singleton.mp hq
      decide
    · intro q t hq ht i hi hi'
      exact (mem_singleton.mp hq).trans (mem_singleton.mp ht).symm
  · decide
  · decide
  · decide
  · decide
  · intro q hq
    obtain rfl := mem_singleton.mp hq
    decide

end
end TorsionRealization.Binary
