import DesignInput
import DesignGDDTools

/-!
# Joining many copies along a common set of extra points

Groups have disjoint ordinary vertices. The same one or two extra
vertices are used for every group. The pair of extra vertices in the
second case is missing, so there is no duplication. Edges between
ordinary groups are supplied by the group-divisible design.
-/
namespace TorsionRealization.Design
open Finset
open scoped Classical
noncomputable section
variable {U B K : Type} {d : ℕ}

def cap (B : Type) (R : U → U → Prop) : B ⊕ U → B ⊕ U → Prop
  | .inl _,.inl _ => False
  | .inr x,.inr y => R x y
  | _,_ => True

def blow (K : Type) (R : U → U → Prop) (x y : K × U) := x.1 ≠ y.1 ∨ R x.2 y.2

def inc (B U : Type) (k : K) : B ⊕ U ↪ B ⊕ (K × U) where
  toFun := Sum.map id (fun v => (k,v))
  inj' := by rintro (x|x) (y|y) e <;> simp_all

lemma along_inc (R : U → U → Prop) (k : K) (x y : B ⊕ (K × U)) :
    along (inc B U k) (cap B R) x y ↔ match x,y with
    | .inl _,.inl _ => False
    | .inl _,.inr (j,_) => k=j
    | .inr (i,_),.inl _ => k=i
    | .inr (i,u),.inr (j,v) => k=i ∧ k=j ∧ R u v := by
  rcases x with x|⟨i,u⟩ <;> rcases y with y|⟨j,v⟩ <;>
    simp [inc,along,Sum.exists,cap]

lemma between (x y : B ⊕ (K × U)) :
    along Function.Embedding.inr (GDD.across K U) x y ↔ match x,y with
    | .inr (i,_),.inr (j,_) => i ≠ j
    | _,_ => False := by
  rcases x with x|⟨i,u⟩ <;> rcases y with y|⟨j,v⟩ <;>
    simp [along,GDD.across]

theorem scale [Fintype K] {R : U → U → Prop} (h : Has d (cap B R))
    (g : Has d (GDD.across K U)) : Has d (cap B (blow K R)) := by
  have sep : ∀ i j : K, ∀ x y, along (inc B U i) (cap B R) x y →
      along (inc B U j) (cap B R) x y → i=j := by
    rintro i j (x|⟨m,u⟩) (y|⟨n,v⟩) <;> rw [along_inc,along_inc] <;> simp <;>
      aesop
  have groups := Has.collect (fun k => h.embed (inc B U k)) sep
  refine (groups.join (g.embed Function.Embedding.inr) ?_).mono_eq ?_
  · rintro (x|⟨m,u⟩) (y|⟨n,v⟩) ⟨k,hk⟩ he <;> rw [between] at he <;>
      rw [along_inc] at hk <;> simp only at hk he
    exact he (hk.1.symm.trans hk.2.1)
  · rintro (x|⟨m,u⟩) (y|⟨n,v⟩) <;> simp only [between,along_inc,cap,blow]
    · simp
    · simp
    · simp
    · by_cases h : m=n <;> simp [h]

end
end TorsionRealization.Design
