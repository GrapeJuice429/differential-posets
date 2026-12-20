import DesignResidueDefs

/-!
# A shared boundary for any number of copies

When the graph on the boundary is wanted, turn it on in a single
copy. The other copies meet that one only on the boundary.
-/
namespace TorsionRealization.Design.Residue
open Function
open scoped Classical
noncomputable section
variable {B U K I : Type} {d : ℕ}
    {X : B → B → Prop} {P : B → U → Prop} {Y : U → U → Prop}

def piece (X : B → B → Prop) (P : B → U → Prop) (Y : U → U → Prop) (k : K) :
    B ⊕ (K × U) → B ⊕ (K × U) → Prop :=
  along (inc B U k) (blend X P Y)

lemma piece_eq (k : K) (x y : B ⊕ (K × U)) :
    piece X P Y k x y ↔ match x,y with
    | .inl b, .inl c => X b c
    | .inl b, .inr (j,u) => k=j ∧ P b u
    | .inr (i,u), .inl b => k=i ∧ P b u
    | .inr (i,u), .inr (j,v) => k=i ∧ k=j ∧ Y u v := by
  rcases x with a|⟨i,u⟩ <;> rcases y with b|⟨j,v⟩ <;>
    simp [piece,along,inc,Sum.exists,blend]

lemma repeat_on [Fintype K] (f : K → B → B → Prop)
    (unique : ∀ b c i j, f i b c → f j b c → i=j)
    (cover : ∀ b c, (∃ k, f k b c) ↔ X b c)
    (h : ∀ k, Has d (blend (f k) P Y)) :
    Has d (blend X (fun b (a : K × U) => P b a.2) (copies K Y)) := by
  have g : ∀ k, Has d (piece (f k) P Y k) := fun k => (h k).embed (inc B U k)
  refine (Has.collect g ?_).mono_eq ?_
  · rintro k l (b|⟨i,u⟩) (c|⟨j,v⟩) x y <;> rw [piece_eq] at x y <;> simp only at x y
    · exact unique b c _ _ x y
    · exact x.1.trans y.1.symm
    · exact x.1.trans y.1.symm
    · exact x.1.trans y.1.symm
  · rintro (b|⟨i,u⟩) (c|⟨j,v⟩) <;> simp [piece_eq,cover,blend,copies]

theorem Switch.replicate [Fintype K] [Nonempty K] (h : Switch d X P Y) :
    Switch d X (fun b (a : K × U) => P b a.2) (copies K Y) := by
  let i : K := Classical.arbitrary K
  refine ⟨repeat_on (fun _ => empty) (by simp [empty])
    (by simp [empty]) (fun _ => h.off),?_⟩
  apply repeat_on (fun k b c => k=i ∧ X b c)
  · exact fun _ _ _ _ e f => e.1.trans f.1.symm
  · simp
  intro k
  by_cases e : k=i
  · exact h.on.mono_eq (by rintro (a|a) (b|b) <;> simp [blend,e])
  exact h.off.mono_eq (by rintro (a|a) (b|b) <;> simp [blend,e,empty])

theorem Switch.transfer (h : Switch d X P Y) {P' : B → I → Prop} {Y' : I → I → Prop}
    (e : U ≃ I) (hp : ∀ b u, P b u ↔ P' b (e u)) (hy : ∀ u v, Y u v ↔ Y' (e u) (e v)) :
    Switch d X P' Y' := by
  have rel (F : B → B → Prop) (x y : B ⊕ U) : blend F P Y x y ↔
      blend F P' Y' ((Equiv.sumCongr (Equiv.refl B) e) x) ((Equiv.sumCongr (Equiv.refl B) e) y) := by
    cases x <;> cases y <;> simp [blend,hp,hy]
  exact ⟨h.off.transfer _ (rel _),h.on.transfer _ (rel _)⟩

end
end TorsionRealization.Design.Residue
