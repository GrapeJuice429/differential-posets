import TowerPivotMany

/-!
# Compatible finite segments by descending from a standard action

At each step the conjugation used to put the next exceptional block
last can be lifted through all the higher inclusions. Arbitrarily long
finite segments then suffice by the finitely branching tree lemma.
-/

noncomputable section
namespace Critical.Descent
open Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] {i : ∀ n, G n →* G (n+1)}

def connected (i : ∀ n, G n →* G (n+1)) {m : ℕ}
    (e : G m ≃* Wreath (G 1) m) : Prop :=
  ∃ f : (j : Fin (m+1)) → G j ≃* Wreath (G 1) j,
    (∀ (j : Fin m) x, f j.succ (i j x) = stdIncl (G 1) j (f j.castSucc x)) ∧
    ∃ a : Wreath (G 1) m, ∀ x, f (Fin.last m) x = MulAut.conj a (e x)

theorem extend {m : ℕ} (e : G (m+1) ≃* Wreath (G 1) (m+1))
    (d : G m ≃* Wreath (G 1) m) (hd : connected i d)
    (b : Wreath (G 1) (m+1))
    (hb : ∀ x, MulAut.conj b (e (i m x)) = stdIncl (G 1) m (d x)) : connected i e := by
  obtain ⟨f,hf,a,ha⟩ := hd
  let v := stdIncl (G 1) m a * b
  let t := e.trans (MulAut.conj v)
  let g : (j : Fin (m+2)) → G j ≃* Wreath (G 1) j :=
    Fin.lastCases (motive := fun j => G j ≃* Wreath (G 1) j) t f
  have cast (j : Fin (m+1)) : g j.castSucc = f j := Fin.lastCases_castSucc j
  have last : g (Fin.last (m+1)) = t := Fin.lastCases_last
  refine ⟨g,?_,v,fun x => by rw [last]; rfl⟩
  refine Fin.lastCases ?_ ?_
  · intro x
    change g (Fin.last (m+1)) (i m x) =
      stdIncl (G 1) m (g (Fin.last m).castSucc x)
    rw [last,cast]
    refine Eq.trans ?_ (congrArg (stdIncl (G 1) m) (ha x).symm)
    change MulAut.conj (stdIncl (G 1) m a * b) (e (i m x)) = _
    rw [map_mul,MulAut.mul_apply,hb,MulAut.conj_apply,MulAut.conj_apply,
      map_mul,map_mul,map_inv]
  · intro j x
    change g j.succ.castSucc (i j x) =
      stdIncl (G 1) j (g j.castSucc.castSucc x)
    rw [cast,cast]
    exact hf _ _

variable [∀ n, Fintype (G n)]

theorem initial_one (h0 : Fintype.card (G 0) = 1)
    (e : G 1 ≃* Wreath (G 1) 1) : connected i e := by
  letI : Subsingleton (G 0) := Fintype.card_le_one_iff_subsingleton.mp h0.le
  letI : Subsingleton (Wreath (G 1) 0) := (Nat.card_eq_one_iff_unique.mp
    (by simp : Nat.card (Wreath (G 1) 0) = 1)).1
  letI : Inhabited (G 0) := ⟨1⟩
  letI := Unique.mk' (G 0)
  letI := Unique.mk' (Wreath (G 1) 0)
  let d : G 0 ≃* Wreath (G 1) 0 := MulEquiv.ofUnique
  have hd : connected i d := by
    let f : (j : Fin 1) → G j ≃* Wreath (G 1) j :=
      Fin.lastCases (motive := fun j => G j ≃* Wreath (G 1) j) d (fun i => Fin.elim0 i)
    exact ⟨f,fun j => Fin.elim0 j,1,fun x => Subsingleton.elim (α := Wreath (G 1) 0) _ _⟩
  apply extend e d hd 1
  intro x
  rw [Subsingleton.elim x 1]
  simp

/-- Every link is obtained by a conjugation at the upper rank. -/
theorem connect_from_actions {r : ℕ} (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (pivot : ∀ n (e : G (n+2) ≃* Wreath (G 1) (n+2)), models i e →
      ∃ j, ∀ x, fixes (e (i (n+1) x)) j) (n : ℕ)
    (e : G (n+1) ≃* Wreath (G 1) (n+1)) (he : models i e) : connected i e := by
  induction n with
  | zero => exact initial_one h0 _
  | succ n ih =>
    obtain ⟨b,d,hd,hb⟩ := descend_pivot h0 hi ht e he (pivot _ _ he)
    exact extend e d (ih d hd) b hb

theorem glue_from_actions {r : ℕ} (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (pivot : ∀ n (e : G (n+2) ≃* Wreath (G 1) (n+2)), models i e →
      ∃ j, ∀ x, fixes (e (i (n+1) x)) j)
    (high : ∀ m, ∃ n, m ≤ n+1 ∧ ∃ e : G (n+1) ≃* Wreath (G 1) (n+1), models i e) :
    ∃ e : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, e (n+1) (i n x) = stdIncl (G 1) n (e n x) := by
  apply glue_wreath
  intro m
  obtain ⟨n,hm,e,he⟩ := high m
  obtain ⟨f,hf,_⟩ := connect_from_actions h0 hi ht pivot _ e he
  exact ⟨fun j => f (j.castLE (Nat.succ_le_succ hm)),fun j => hf (j.castLE hm)⟩

end Critical.Descent
