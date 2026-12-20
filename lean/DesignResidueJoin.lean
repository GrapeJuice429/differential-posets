import DesignResidueTile

/-!
# Filling the boundary, the bulk, and the links between them

The two parts share one spare point. On the boundary it accounts for
a parallel class of cliques. In the bulk it is the spare point of the
finite-field construction.
-/
namespace TorsionRealization.Design.Residue
open Function Finset
open scoped Classical
noncomputable section

variable {B U K I : Type} {d : ℕ} {X F : B → B → Prop} {Y Z : U → U → Prop}
    {R : I → I → Prop}

def left (B U : Type) : Unit ⊕ B ↪ Unit ⊕ (B ⊕ U) where
  toFun := Sum.map id Sum.inl
  inj' := by rintro (x|x) (y|y) h <;> simp_all

def right (B U : Type) : Unit ⊕ U ↪ Unit ⊕ (B ⊕ U) where
  toFun := Sum.map id Sum.inr
  inj' := by rintro (x|x) (y|y) h <;> simp_all

lemma spares (h : Has d (cap Unit F)) (k : Has d (cap Unit Z)) :
    Has d (cap Unit (blend F empty Z)) := by
  refine ((h.embed (left B U)).join (k.embed (right B U)) ?_).mono_eq ?_
  · rintro (x|x|x) (y|y|y) <;>
      simp [along,left,right,Sum.exists,cap.eq_1,cap.eq_2,cap.eq_3]
  · rintro (x|x|x) (y|y|y) <;>
      simp [along,left,right,Sum.exists,cap.eq_1,cap.eq_2,cap.eq_3,empty,
        blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4]

lemma install (h : Has d (cap Unit F)) (k : Has d (cap Unit Z))
    (s : Has d (blend X allPairs Y))
    (bx : ∀ b c, X b c → F b c → False) (uy : ∀ u v, Y u v → Z u v → False) :
    Has d (cap Unit (blend (fun b c => X b c ∨ F b c) allPairs (fun u v => Y u v ∨ Z u v))) := by
  have link (a b : B ⊕ U) (e : blend X allPairs Y a b) (f : blend F empty Z a b) : False := by
    rcases a with a|a <;> rcases b with b|b
    · exact bx a b e f
    · exact f
    · exact f
    exact uy a b e f
  refine (((s.embed Embedding.inr).join (spares h k) ?_)).mono_eq ?_
  · rintro _ _ ⟨x,y,rfl,rfl,e⟩ f
    exact link x y e f
  · rintro (x|x|x) (y|y|y) <;>
      simp [along,cap.eq_1,cap.eq_2,cap.eq_3,empty,allPairs,
        blend.eq_1,blend.eq_2,blend.eq_3,blend.eq_4]

def remaining (R : I → I → Prop) (i j : I) := i ≠ j ∧ ¬R i j

def holes (Y Z : U → U → Prop) (u v : U) := Y u v ∨ Z u v

theorem recover {H : B → B → Prop}
    (h : Has d (cap Unit F)) (k : Has d (cap Unit (remaining (holes Y Z))))
    (s : Switch d X allPairs Y)
    (description : ∀ b c, (X b c ∨ F b c) ↔ H b c)
    (bx : ∀ b c, X b c → F b c → False) (yz : ∀ u v, Y u v → Z u v → False) :
    Has d (cap Unit (blend H allPairs (remaining Z))) := by
  have off (u v) (a : Y u v) (b : remaining (holes Y Z) u v) : False := b.2 (.inl a)
  have f : (fun i j => X i j ∨ F i j) = H :=
    funext fun i => funext fun j => propext (description i j)
  have g : (fun i j => Y i j ∨ remaining (holes Y Z) i j) = remaining Z := by
    funext i j
    apply propext
    unfold remaining holes
    have := s.sep i j
    have := yz i j
    tauto
  simpa only [f,g] using install h k s.on bx off

lemma add_hits {S T : U → Prop} [Fintype U] (h : ∀ x, S x → T x → False) :
    hits (fun x => S x ∨ T x) = hits S + hits T := by
  rw [hits,hits,hits,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : S i
  · simp [e]
    exact h _ e
  simp [e]

lemma copy_hits [Fintype K] [Fintype I] (k : K) (i : I) :
    hits (copies K R (k,i)) = hits (R i) := by
  rw [hits_prod]
  have eq (j : K) :
      hits (fun a => copies K R (k,i) (j,a)) = if k=j then hits (R i) else 0 := by
    by_cases h : k=j <;> simp [copies,h]
    exact hits.eq_zero.mpr (by simp)
  simp_rw [eq]
  rw [Fintype.sum_ite_eq]

lemma Switch.progression [Fintype B] [Fintype U] [Fintype I] [Nonempty U] [Nonempty I]
    (hd : 3 ≤ d) (hb : d-1 ∣ Fintype.card B)
    (s : Switch d X allPairs Y) (h : Admissible d R) :
    ∃ L : ℕ, 0 < L ∧ ∀ g : ℕ, 0 < g → L ∣ g →
      FullCovered d g (holes (Residue.rows I Y) (copies U R)) := by
  have t := s.rows (I := I)
  apply full_progression hd
  · rintro i j (a|a)
    · exact t.sep _ _ a
    exact fun l => h.sep _ _ a.2 (congrArg Prod.snd l)
  · rintro i j (a|a)
    · exact .inl (t.sym _ _ a)
    exact .inr ⟨a.1.symm,h.sym _ _ a.2⟩
  · rintro ⟨i,x⟩
    have off (y : U × I) (a : Residue.rows I Y (i,x) y) (b : copies U R (i,x) y) : False :=
      s.sep _ _ a.2 b.1
    unfold holes
    rw [add_hits off,copy_hits]
    exact dvd_add (t.degree hb _) (h.deg _)

end
end TorsionRealization.Design.Residue
