import DesignResidueJoin
import DesignInterpolateGlue

/-!
# Seeds of every prescribed residue

The copy count of a punctured design grows along one progression.
A fixed extra collection of holes lies in the boundary and determines
the residue. Its internal pairs are covered once, even though the
number of copies in the main design is unbounded.
-/
namespace TorsionRealization.Design.Residue
open Function Finset
open scoped Classical
noncomputable section

variable {I B J K U : Type} {d : ℕ} {R : I → I → Prop} {X F : B → B → Prop}
    {P : B → U → Prop} {Y : U → U → Prop}

def parts (K J I : Type) := (Equiv.sumProdDistrib K J I)

lemma union_copies (R : I → I → Prop) (i j : (K ⊕ J) × I) :
    blend (remaining (copies K R)) allPairs (remaining (copies J R))
      (parts K J I i) (parts K J I j) ↔ remaining (copies (K ⊕ J) R) i j := by
  rcases i with ⟨k|l,a⟩ <;> rcases j with ⟨m|n,b⟩ <;>
    simp [parts,Equiv.sumProdDistrib,remaining,copies,allPairs,ne_eq,
      blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4]

lemma assemble [Fintype I] [Fintype K] [Fintype J]
    (h : Has d (cap Unit (blend (remaining (copies K R)) allPairs (remaining (copies J R))))) :
    FullCovered d (Fintype.card (K × I) + Fintype.card (J × I)) R := by
  let e := parts K J I
  refine ⟨Unit ⊕ ((K × I) ⊕ (J × I)), K ⊕ J,inferInstance,inferInstance,
    e.toEmbedding.trans Embedding.inr,?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_sum,Nat.add_comm]
  · rw [Fintype.card_sum,add_mul,Fintype.card_prod,Fintype.card_prod]
  change Has d (puncture (e.toEmbedding.trans (.inr : _ ↪ Unit ⊕ _)) (copies (K ⊕ J) R))
  rw [puncture_cap]
  apply h.mono_eq
  rintro (x|x) (y|y) <;> simp only [cap.eq_1,cap.eq_2,cap.eq_3]
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  change _ ↔ e.toEmbedding i ≠ e.toEmbedding j ∧ ¬ along e.toEmbedding _ (e.toEmbedding i) (e.toEmbedding j)
  rw [along.apply,e.toEmbedding.injective.ne_iff]
  exact union_copies _ i j

lemma together [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {H : B → B → Prop}
    (h : Has d (cap Unit F))
    (s : Switch d X allPairs Y)
    (k : Has d (cap Unit (remaining (copies J (holes (rows I Y) (copies U R))))))
    (description : ∀ b c, (X b c ∨ F b c) ↔ H b c)
    (bx : ∀ b c, X b c → F b c → False) :
    Has d (cap Unit (blend H allPairs (remaining (copies (J × U) R)))) := by
  have t := (s.rows (I := I)).replicate (K := J)
  have a : Has d (cap Unit (remaining
      (holes (copies J (rows I Y)) (copies J (copies U R))))) := by
    apply k.mono_eq
    rintro (x|x) (y|y) <;> simp only [cap.eq_1,cap.eq_2,cap.eq_3]
    simp only [holes,copies,remaining,and_or_left]
  have no (x y : J × U × I) (l : copies J (rows I Y) x y)
      (r : copies J (copies U R) x y) : False :=
    s.sep _ _ l.2.2 r.2.1
  have c := recover h a t description bx no
  let eq := (Equiv.prodAssoc J U I).symm
  apply c.transfer (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) eq))
  rintro (x|x|⟨j,u,i⟩) (y|y|⟨m,v,z⟩) <;>
    simp [eq,remaining,copies,allPairs,and_assoc,ne_eq,cap.eq_1,cap.eq_2,cap.eq_3,
      blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4]

theorem append [Fintype I] [Nonempty I] [Fintype B] [Fintype U] [Nonempty U]
    (hd : 3 ≤ d) (hb : d-1 ∣ Fintype.card B) (hr : Admissible d R)
    (s : Switch d X P Y) {H : B → B → Prop}
    (h : Has d (cap Unit F)) (description : ∀ b c, (X b c ∨ F b c) ↔ H b c)
    (bx : ∀ b c, X b c → F b c → False) :
    ∃ L : ℕ, 0 < L ∧ ∀ g : ℕ, 0 < g → L ∣ g →
      ∃ (J : Type) (_ : Fintype J), Fintype.card (J × I) = g ∧
        Has d (cap Unit (blend H allPairs (remaining (copies J R)))) := by
  haveI : Nonempty (Cube d B) := ⟨fun _ => ⟨0, by omega⟩⟩
  have t := s.fill hd
  obtain ⟨L,hL,win⟩ := t.progression hd hb hr
  refine ⟨L,hL,?_⟩
  intro g hg dv
  obtain ⟨J,_,hj,k⟩ := (win g hg dv).canonical
  haveI : Nonempty J := by
    rw [Fintype.card_prod] at hj
    exact Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right (hj ▸ hg))
  refine ⟨J × (Cube d B × U),inferInstance,?_,together h t k description bx⟩
  exact (Fintype.card_congr (Equiv.prodAssoc _ _ _)).trans hj

end
end TorsionRealization.Design.Residue
