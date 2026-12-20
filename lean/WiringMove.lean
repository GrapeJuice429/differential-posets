import WiringSupply

/-!
# Moving an edge label from each end to a new cross edge

At a given core point this is a partial bijection between sites and
colors. Membership in its range agrees at both ends of a core edge.
-/
namespace TorsionRealization.Wiring.Supply
open Finset Graph Round Special
open scoped Classical
noncomputable section
variable {n y t : ℕ} {S A : Type} [AddCommGroup A] [Fintype A] [NeZero n]
  {Q : Requests A S} {b : Batches n t A} (D : Supply Q b y)

def chosen (k : Ticket Q) (i : Bool) := b.code (signed Q k i,D.col (k,i))
def moves (p : Point n) (u : Site Q) (j : ZMod n) : Prop :=
  ∃ i, D.send u.1 i p u.2 ∧ D.chosen u.1 i = j
def used (p : Point n) (j : ZMod n) : Prop := ∃ u, D.moves p u j

def cross (p : Point n) (u : Site Q) : Tag :=
  if D.send u.1 false p u.2 then .pos else
  if D.send u.1 true p u.2 then .neg else .blank

lemma cross_of {p : Point n} {u : Site Q} {i} (h : D.send u.1 i p u.2) :
    D.cross p u = if i then .neg else .pos := by
  cases i
  · simp [cross,h]
  · have k : ¬D.send u.1 false p u.2 := fun t => Bool.false_ne_true ((D.unique t h).mpr rfl)
    simp [cross,k,h]

lemma cross_pos (p : Point n) (u : Site Q) :
    D.cross p u = .pos ↔ D.send u.1 false p u.2 := by
  unfold cross
  split_ifs <;> simp_all

lemma cross_neg (p : Point n) (u : Site Q) :
    D.cross p u = .neg ↔ D.send u.1 true p u.2 := by
  refine ⟨?_,fun t => D.cross_of t⟩
  unfold cross
  split_ifs <;> simp_all

lemma cross_apex (p : Point n) (u : Site Q) : D.cross p u ≠ .apex := by
  unfold cross
  split_ifs <;> decide

def value (p : Point n) (u : Site Q) : A :=
  weight (Q.label (group Q u).1) (D.cross p u)

lemma value_of {p : Point n} {u : Site Q} {j} (h : D.moves p u j) :
    D.value p u = b.base j := by
  obtain ⟨i,e,rfl⟩ := h
  rw [value,D.cross_of e,chosen,b.base_on]
  cases i <;> rfl

lemma has_move {p : Point n} {u : Site Q} (h : D.value p u ≠ 0) : ∃ j, D.moves p u j := by
  by_cases h₁ : D.send u.1 false p u.2
  · exact ⟨_,false,h₁,rfl⟩
  by_cases h₂ : D.send u.1 true p u.2
  · exact ⟨_,true,h₂,rfl⟩
  exact (h (by simp [value,cross,h₁,h₂,weight])).elim

lemma right_unique {p : Point n} {u : Site Q} {j l}
    (h : D.moves p u j) (k : D.moves p u l) : j = l := by
  obtain ⟨i,a,rfl⟩ := h
  obtain ⟨t,e,rfl⟩ := k
  rw [(D.unique a e).mpr rfl]

lemma left_unique {p : Point n} {u v : Site Q} {j}
    (h : D.moves p u j) (k : D.moves p v j) : u = v := by
  rcases u with ⟨u,c⟩
  rcases v with ⟨v,d⟩
  obtain ⟨i,a,rfl⟩ := h
  obtain ⟨t,e,hc⟩ := k
  have eq : (v,t) = (u,i) := D.inj (congrArg Prod.snd (b.inj hc))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact Prod.ext rfl ((D.unique a e).mp rfl)

lemma other {p q : Point n} (ne : p ≠ q) (h : D.used p (color p q)) :
    D.used q (color p q) := by
  obtain ⟨⟨k,c⟩,i,e,w⟩ := h
  exact ⟨(k,!c),i,D.flip e ne w.symm,w⟩

lemma unspent (p : Point n) (a : NZ A) (i : Fin t)
    (hi : i.val < Fintype.card A + 1) : ¬D.used p (b.code (a,i)) := by
  rintro ⟨u,z,_,e⟩
  have eq : D.col (u.1,z) = i := congrArg Prod.snd (b.inj e)
  exact hi.not_ge (eq ▸ D.late _)

variable {H : Type} [AddCommGroup H] {π : A →+ H} (s : Switch π t)

/-- A switch respects all the columns assigned to special points. -/
def Quiet (s : Switch π t) := ∀ i : Fin t, Fintype.card A + 1 ≤ i.val → s.perm i = Equiv.refl _

lemma fixed (hs : Quiet s) {p : Point n} {j} (h : D.used p j) (x : Point n) :
    b.dye s x j = b.base j := by
  obtain ⟨u,i,_,rfl⟩ := h
  unfold Batches.dye
  split
  · rw [chosen,b.on_code,b.base_on]
    dsimp only
    rw [hs _ (D.late _)]
    rfl
  rfl

end
end TorsionRealization.Wiring.Supply
