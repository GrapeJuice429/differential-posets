import SpecialLocalMatch

/-!
# The two monochromatic parts of a special star

The small blocks have size d. Large blocks, when present, are columns of
size 2d. Each mixed block uses a port of size two on each side. The pencil
equation takes account of all three sizes without counting the rows of
the individual designs.
-/
namespace TorsionRealization.Special
open Finset Design
open scoped Classical
noncomputable section

variable {X Y I K : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype K]
variable {d : ℕ}

def together {B : Type} [Fintype B] (f : B → Finset X) (x z : X) :=
  hits fun b => x ∈ f b ∧ z ∈ f b

def through {B : Type} [Fintype B] (f : B → Finset X) (x : X) :=
  hits fun b => x ∈ f b

omit [Fintype X] in
@[simp] lemma together_self {B : Type} [Fintype B] (f : B → Finset X) (x : X) :
    together f x x = through f x := hits.congr fun _ => by simp

lemma together_sum {B : Type} [Fintype B] {f : B → Finset X}
    (h : ∀ b, (f b).card = d) (x : X) :
    (∑ z, together f x z) = d * through f x := by
  unfold together through hits
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases hx : x ∈ f b
  · simp only [hx, true_and, if_true, mul_one]
    rw [← card_filter]; simp [h]
  · simp [hx]

/-- Pure designs together with the slots reserved for mixed blocks. -/
structure Side (d : ℕ) (I X : Type) [Fintype I] where
  small : Finset (Finset X)
  K : Type
  [fin : Fintype K]
  large : K → Finset X
  port : I → Finset X
  size : ∀ b : small, (b : Finset X).card = d
  wide : ∀ k, (large k).card = 2*d
  two : ∀ i, (port i).card = 2
  unique : ∀ x z, x ≠ z →
    together (fun b : small => b.val) x z + together large x z + together port x z = 1

attribute [instance] Side.fin

namespace Side

/-- Insert a supplied decomposition in the pairs left over from the
explicit columns and ports. -/
def ofDesign (port : I → Finset X) (large : K → Finset X)
    (hp : ∀ i, (port i).card = 2) (hl : ∀ k, (large k).card = 2*d)
    {R : X → X → Prop} (h : Has d R)
    (hu : ∀ x z, x ≠ z →
      (if R x z then 1 else 0) + together large x z + together port x z = 1) :
    Side d I X where
  small := h.choose
  K := K
  large := large
  port := port
  size b := h.choose_spec.1.size b b.2
  wide := hl
  two := hp
  unique x z ne := by
    rw [← hu x z ne]
    congr 2
    split
    · rename_i hz
      obtain ⟨b,hb,hx,hz⟩ := ((h.choose_spec.2 x z).mpr hz).2
      exact hits.eq_one.mpr ⟨⟨b,hb⟩,⟨hx,hz⟩,fun c hc =>
        Subtype.ext (h.choose_spec.1.linear ne c.2 hb hc.1 hc.2 hx hz)⟩
    · rename_i hz
      exact hits.eq_zero.mpr fun b hb =>
        hz ((h.choose_spec.2 x z).mp ⟨ne,b,b.2,hb⟩)

variable (P : Side d I X)

/-- Double count incidences with a second vertex, allowing equality. -/
theorem pencil (x : X) :
    d * reps P.small x + 2*d * through P.large x + 2 * through P.port x + 1 =
    reps P.small x + through P.large x + through P.port x + Fintype.card X := by
  let f (b : P.small) := b.val
  let g (z : X) := together f x z + together P.large x z + together P.port x z
  have off (z : X) : g z + (if x = z then 1 else 0) =
      (if x = z then g x else 0) + 1 := by
    by_cases h : x = z
    · subst z; simp
    · simp [h, g, f, P.unique x z h]
  have total := sum_congr (s₁ := univ) rfl (fun z _ => off z)
  simp only [sum_add_distrib, sum_ite_eq] at total
  have hf : (∑ z, together f x z) = d * through f x := together_sum P.size x
  simp only [mem_univ, if_true, sum_const, card_univ, smul_eq_mul, mul_one,
    g, sum_add_distrib, hf, together_sum P.wide, together_sum P.two, together_self] at total
  exact total

abbrev Pure := (↥P.small ⊕ P.K)

def block : P.Pure → Finset X
  | .inl b => b.val
  | .inr k => P.large k

omit [Fintype X] in
lemma block_size (b : P.Pure) : (P.block b).card = d ∨ (P.block b).card = 2*d := by
  cases b with
  | inl b => exact .inl (P.size b)
  | inr k => exact .inr (P.wide k)

omit [Fintype X] in
lemma pure_unique (x z : X) (ne : x ≠ z) :
    together P.block x z + together P.port x z = 1 := by
  unfold together
  rw [hits.plus]
  exact P.unique x z ne

omit [Fintype X] in
lemma pure_count (x : X) :
    through P.block x = reps P.small x + through P.large x := by
  unfold through
  rw [hits.plus]
  rfl

end Side


def delta (ex : Bool) : ℕ := if ex then 1 else 0

variable {u y : ℕ} {ex : Bool}

lemma twice (hd : 8 ≤ d) (hy : 3*y = (d-1)*u) : 2*d*u = 2*(3*y+u) := by
  rw [mul_assoc,hy, ← Nat.succ_mul, show (d-1).succ = d by omega]

private lemma replication {s c p t q : ℕ} (hd : 8 ≤ d)
    (he : d*s + 2*d*c + 2*p + 1 = s+c+p+q) (ht : t + 2*p = q) :
    (d-1)*(s+c+p+t) + 1 + d*(p+c) = d*q := by
  have h : d = (d-1)+1 := by omega
  have a : d*(s+c+p+t) = ((d-1)+1)*(s+c+p+t) := congrArg (·*(s+c+p+t)) h
  linarith only [he,ht,a,congrArg (d*·) ht]

lemma Side.edge (P : Side d I X) (hd : 8 ≤ d) (hy : 3*y = (d-1)*u)
    (hq : Fintype.card X = 3*y+1+delta ex)
    (x : X) (t : ℕ) (ht : t + 2*through P.port x = Fintype.card X)
    (hc : through P.port x + through P.large x = delta ex) :
    2*(through P.block x + through P.port x + t) = 2*d*u+2 := by
  rw [P.pure_count]
  have h := replication hd (P.pencil x) ht
  rw [hc, hq] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < d-1 by omega)
  have h' := congrArg (d*·) hy
  linarith only [h,h',show d = (d-1)+1 by omega]

lemma Side.three (P : Side d I X) (hd : 8 ≤ d) (hy : 3*y = (d-1)*u)
    (hq : Fintype.card X = 3*y+1+delta ex)
    (x : X) (t : ℕ) (ht : t + 2*through P.port x = Fintype.card X)
    (hc : through P.port x + through P.large x = y + delta ex) :
    3*(through P.block x + through P.port x + t) = 2*d*u+3 := by
  rw [P.pure_count]
  have h := replication hd (P.pencil x) ht
  rw [hc, hq] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < d-1 by omega)
  have h' := congrArg (d*·) hy
  linarith only [h,h',show d = (d-1)+1 by omega]

/-- The opposite-sign pairs already used by mixed blocks. -/
def shared (P : Side d I X) (Q : Side d I Y) (x : X) (y : Y) :=
  ∃ i, x ∈ P.port i ∧ y ∈ Q.port i

def UniqueCross (P : Side d I X) (Q : Side d I Y) :=
  ∀ x y i j, x ∈ P.port i → y ∈ Q.port i → x ∈ P.port j → y ∈ Q.port j → i = j

variable {P : Side d I X} {Q : Side d I Y}

omit [Fintype X] [Fintype Y] in
lemma UniqueCross.symm (h : UniqueCross P Q) : UniqueCross Q P :=
  fun y x i j a b c d => h x y i j b a d c

omit [Fintype X] [Fintype Y] in
lemma UniqueCross.count (h : UniqueCross P Q) (x : X) (z : Y) :
    hits (fun i => x ∈ P.port i ∧ z ∈ Q.port i) =
      if shared P Q x z then 1 else 0 := by
  split
  · next hz =>
    obtain ⟨i,a,b⟩ := hz
    exact hits.eq_one.mpr ⟨i,⟨a,b⟩, fun j c => h x z j i c.1 c.2 a b⟩
  · next hz => exact hits.eq_zero.mpr fun i h => hz ⟨i,h⟩

omit [Fintype X] in
lemma UniqueCross.row (h : UniqueCross P Q) (x : X) :
    hits (shared P Q x) = 2 * through P.port x := by
  unfold hits
  simp_rw [← h.count]
  unfold hits through
  rw [sum_comm]
  unfold hits
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hx : x ∈ P.port i
  · simp only [hx,true_and,if_true,mul_one]
    rw [← card_filter]; simp [Q.two]
  · simp [hx]

omit [Fintype Y] in
lemma UniqueCross.col (h : UniqueCross P Q) (z : Y) :
    hits (fun x => shared P Q x z) = 2 * through Q.port z := by
  rw [← h.symm.row]
  exact hits.congr fun _ => by simp only [shared, and_comm]

end
end TorsionRealization.Special
