import WiringMove

/-!
# Global and local labels

The tag at a special point distinguishes the apex and the two signs.
The values read by the core agree with these tags on shared vertices.
-/
namespace TorsionRealization.Wiring
open Finset Graph Round Special
open scoped Classical
noncomputable section
variable {n y t : ℕ} {S A : Type} [AddCommGroup A]
abbrev Vertex (Q : Requests A S) (n : ℕ) := Vtx (group Q) (Point n)

namespace Supply
variable [Fintype A] [NeZero n] {Q : Requests A S} {b : Batches n t A} (D : Supply Q b y)

def shut (v : Line (Point n)) : Prop :=
  ∃ p q, edge p q = v ∧ D.used p (color p q)

lemma shut_iff (p q : Point n) : D.shut (edge p q) ↔ D.used p (color p q) := by
  refine ⟨?_,fun h => ⟨p,q,rfl,h⟩⟩
  rintro ⟨x,z,e,h⟩
  simp only [edge,Sum.inl.injEq,Sym2.eq_iff] at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  by_cases ne : x = z
  · simpa [ne] using h
  rw [Round.comm]
  exact D.other ne h

def tags : Vertex Q n → Tag
  | .inl _ => .blank
  | .inr (.inl (p,u)) => D.cross p u
  | .inr (.inr (.inl s)) => if Q.exceptional s.1 then .apex else .blank
  | .inr (.inr (.inr _)) => .blank

def ink (f : ZMod n → A) : Vertex Q n → A
  | .inl l => if D.shut l then 0 else paint f l
  | .inr (.inl (p,u)) => D.value p u
  | .inr (.inr (.inl s)) => if Q.exceptional s.1 then Q.label s.1 else 0
  | .inr (.inr (.inr _)) => 0

def label := D.ink b.base

@[simp] lemma loop (f : ZMod n → A) (p : Point n) :
    D.ink f (.inl (edge p p)) = 0 := by simp [ink]

@[simp] lemma endpt (f : ZMod n → A) (p : Point n) :
    D.ink f (.inl (tip p)) = 0 := by simp [ink]

lemma actual (f : ZMod n → A) {p q : Point n} (ne : p ≠ q) :
    D.ink f (.inl (edge p q)) = if D.used p (color p q) then 0 else f (color p q) := by
  simp only [ink,shut_iff,paint_edge f ne]

variable {H : Type} [AddCommGroup H] {π : A →+ H} (s : Switch π t)

lemma projects (p : Point n) (v : Vertex Q n) :
    π (D.label v) = π (D.ink (b.dye s p) v) := by
  rcases v with (l|⟨q,u⟩|w|x)
  · unfold label
    simp only [ink,b.agree s p l,apply_ite π]
  all_goals rfl

lemma status (p : Point n) (v : Vertex Q n) :
    D.ink (b.dye s p) v = 0 ↔ D.label v = 0 := by
  rcases v with (l|⟨q,u⟩|w|x)
  · by_cases h : D.shut l
    · simp [ink,h,label]
    · simpa only [ink,h,if_false,label] using b.held s p l
  all_goals rfl

variable [Fintype S]

lemma agrees (u : Site Q) {v : Vertex Q n} (hv : v ∈ star (group Q) (.inr u)) :
    D.label v = weight (Q.label (group Q u).1) (D.tags v) := by
  rcases v with (l|⟨p,x⟩|s|w)
  · exact (left_out _ hv).elim
  · rw [(right_cross _).mp hv]
    rfl
  · rw [(hub_mem _).mp hv]
    simp only [ink,label,tags]
    split <;> rfl
  · rfl

omit [Fintype S] in
lemma apex_iff (v : Vertex Q n) : D.tags v = .apex ↔
    ∃ s : S × Bool, v = .inr (.inr (.inl s)) ∧ Q.exceptional s.1 := by
  rcases v with (l|⟨p,x⟩|s|w)
  · simp [tags]
  · simp [tags,cross_apex]
  · simp [tags]
  · simp [tags]

lemma label_zero (u : Site Q) {v : Vertex Q n} (hv : v ∈ star (group Q) (.inr u)) :
    D.label v = 0 ↔ D.tags v = .blank := by
  rw [D.agrees _ hv]
  cases D.tags v <;> simp [weight,Q.nz]

end Supply
end
end TorsionRealization.Wiring
