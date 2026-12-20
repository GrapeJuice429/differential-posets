import BlocksSwitch
import Mathlib.Algebra.Ring.Fin

/-! # The two-factor Hamilton cycle of §2

With n+1 points the finite points are indexed modulo n. For midpoint j
the factor has sum color 2j. The tour visits infinity and then j plus
0, 2, -2, 4, -4, ... , n-1, -(n-1). Its last edge returns to infinity. -/

namespace TorsionRealization.Round.Tour
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

/-- Nonnegative representatives of the successive offsets, at positions 1 to n. -/
def offset (n i : ℕ) : ℕ := if i % 2 = 0 then i else if i = 1 then 0 else n+1-i

def vertex (j : ZMod n) (i : Fin (n+1)) : Point n :=
  if i.val = 0 then none else some (j + (offset n i.val : ZMod n))

omit [NeZero n] in
lemma small (hn : Odd n) {i : ℕ} (hp : 1 ≤ i) (hi : i ≤ n) : offset n i < n := by
  rw [Nat.odd_iff] at hn
  unfold offset
  split_ifs <;> omega

theorem bijective (j : ZMod n) (hn : Odd n) : Function.Bijective (vertex j) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Point,ZMod.card]⟩
  intro i k h
  apply Fin.ext
  unfold vertex at h
  split_ifs at h with hi hk hk
  · omega
  · have h' := congrArg ZMod.val (add_left_cancel (Option.some.inj h))
    rw [ZMod.val_natCast_of_lt (small hn (by omega : 1 ≤ i.val) (by omega)),
      ZMod.val_natCast_of_lt (small hn (by omega : 1 ≤ k.val) (by omega))] at h'
    rw [Nat.odd_iff] at hn
    unfold offset at h'
    split_ifs at h' <;> omega

omit [NeZero n] in
theorem offset_odd {i : ℕ} (hi : i % 2 = 1) (h : i ≤ n) :
    (offset n i : ZMod n) = -((i-1 : ℕ) : ZMod n) := by
  rw [offset,if_neg (by omega)]
  split
  · subst i; simp
  rw [show n+1-i = n-(i-1) by omega,Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub]

omit [NeZero n] in
theorem edges (j : ZMod n) (hn : Odd n) (i : Fin (n+1)) :
    color (vertex j i) (vertex j (i+1)) =
      if i.val % 2 = 0 then j+j else (j+1)+(j+1) := by
  have odd := Nat.odd_iff.mp hn
  by_cases last : i = Fin.last n
  · subst i
    simp only [vertex,Fin.last_add_one,Fin.val_zero,Fin.val_last,↓reduceIte,if_neg (by omega : n ≠ 0),
      color,if_neg (by omega : n % 2 ≠ 0)]
    by_cases h : n = 1
    · subst n
      exact Subsingleton.elim _ _
    rw [show offset n n = 1 by unfold offset; split_ifs <;> omega,Nat.cast_one]
  have after : (i+1).val = i.val+1 := by rw [Fin.val_add_one,if_neg last]
  have bound : i.val+1 ≤ n := by have := (i+1).isLt; omega
  simp only [vertex,after,if_neg (by omega : i.val+1 ≠ 0)]
  by_cases hi : i.val = 0
  · simp [hi,offset,color]
  rw [if_neg hi,color]
  split
  · rename_i he
    rw [offset_odd (by omega : (i.val+1)%2 = 1) bound]
    simp [offset,he]
    abel
  · rename_i ho
    rw [offset_odd (by omega : i.val%2 = 1) (by omega),
      show offset n (i.val+1) = i.val+1 by rw [offset,if_pos (by omega)],
      Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    abel

/-- The finite formula for the pair in the displayed matching.
The abbreviation ∞ in the paper corresponds to none. -/
theorem midpoint (j : ZMod n) (hn : Odd n) (p q : Point n) (hne : p ≠ q) :
    color p q = j+j ↔
      (p = none ∧ q = some j) ∨ (q = none ∧ p = some j) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n/2 ∧
        ((p = some (j-k) ∧ q = some (j+k)) ∨ (q = some (j-k) ∧ p = some (j+k))) := by
  cases p <;> cases q
  · contradiction
  · simp [color]
    exact ⟨double_inj hn,fun e => by rw [e]⟩
  · simp [color]
    exact ⟨double_inj hn,fun e => by rw [e]⟩
  · rename_i x y
    simp only [color,Option.some.injEq,reduceCtorEq,false_and,false_or]
    constructor
    · intro h
      let a := y-j
      have ay : y = j+a := by dsimp [a]; abel
      have ax : x = j-a := by apply add_right_cancel (b := y); rw [h,ay]; abel
      have nz : a ≠ 0 := by
        intro h0
        rw [ax,ay,h0,add_zero,sub_zero] at hne
        contradiction
      have hv := ZMod.val_lt a
      have av : a.val ≠ 0 := by simpa using nz
      by_cases s : a.val ≤ n/2
      · refine ⟨a.val,by omega,s,.inl ?_⟩
        rw [ZMod.natCast_zmod_val]
        exact ⟨ax,ay⟩
      refine ⟨n-a.val,by omega,by omega,.inr ?_⟩
      rw [Nat.cast_sub hv.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub,sub_neg_eq_add,
        ← sub_eq_add_neg]
      exact ⟨ay,ax⟩
    · rintro ⟨k,_,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> abel

/-- A cyclic enumeration whose two neighbors at every vertex are exactly
the two partners dictated by the given colors. -/
def Hamilton (a b : ZMod n) : Prop :=
  3 ≤ n ∧ ∃ e : Fin (n+1) ≃ Point n, ∀ i q, q ≠ e i →
    ((color (e i) q = a ∨ color (e i) q = b) ↔ q = e (i+1) ∨ q = e (i-1))

private lemma next_ne (i : Fin (n+1)) : i+1 ≠ i := by
  have ne := NeZero.ne n
  intro h
  have e := congrArg Fin.val h
  rw [Fin.val_add_one] at e
  split at e
  · rename_i last
    rw [last, Fin.val_last] at e
    omega
  omega

omit [NeZero n] in
private lemma alternate (hn : Odd n) (i : Fin (n+1)) :
    (i+1).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
  rw [Nat.odd_iff] at hn
  rw [Fin.val_add_one]
  split
  · rename_i h
    rw [h,Fin.val_last]
    omega
  omega

theorem hamilton (j : ZMod n) (hn : Odd n) (hs : 3 ≤ n) :
    Hamilton (j+j) ((j+1)+(j+1)) := by
  let e := Equiv.ofBijective _ (bijective j hn)
  refine ⟨hs,e,?_⟩
  intro i q ne
  have prev := edges j hn (i-1)
  have parity := alternate hn (i-1)
  rw [sub_add_cancel, comm] at prev
  rw [sub_add_cancel] at parity
  have after := edges j hn i
  have eq (l : Fin (n+1)) (hl : l ≠ i) :
      color (e i) q = color (e i) (e l) ↔ q = e l := by
    constructor
    · intro h
      have eq' : (⟨q,ne⟩ : {q // q ≠ e i}) = ⟨e l,e.injective.ne hl⟩ :=
        injective hn (e i) h
      exact congrArg Subtype.val eq'
    · rintro rfl
      rfl
  rw [← eq _ (next_ne i),← eq _ (by intro h; exact next_ne (i-1) (by rw [sub_add_cancel,h]))]
  change _ ↔ color (e i) q = color (vertex j i) (vertex j (i+1)) ∨
    color (e i) q = color (vertex j i) (vertex j (i-1))
  rw [after,prev]
  split_ifs <;> tauto

/-- The implementation colors edges by the sum of their endpoints.
Doubling every finite point and fixing infinity identifies the two tours. -/
theorem consecutive (j : ZMod n) (hn : Odd n) (hs : 3 ≤ n) : Hamilton j (j+1) := by
  let d := Equiv.ofBijective (fun x : ZMod n => x+x)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⦃_ _⦄ h => double_inj hn h,rfl⟩)
  let D : Point n ≃ Point n := Equiv.optionCongr d
  have double (p q : Point n) : color (D p) (D q) = color p q + color p q := by
    cases p <;> cases q <;> simp [D,d,color]
    abel
  have eq (p q : Point n) (k : ZMod n) :
      color p q = k ↔ color (D p) (D q) = k+k := by
    rw [double]
    exact ⟨fun h => by rw [h],double_inj hn⟩
  obtain ⟨_,e,he⟩ := hamilton j hn hs
  refine ⟨hs,e.trans D.symm,?_⟩
  intro i q ne
  have h : D q ≠ e i := by simpa [Equiv.trans_apply,← D.eq_symm_apply] using ne
  rw [eq _ _ j,eq _ _ (j+1)]
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply,he i _ h,← D.eq_symm_apply]

/-- Each label has a reserved Hamilton cycle, the same at both ends
and preserved by every admissible permutation. -/
theorem reserved {A H : Type} [AddCommGroup A] [AddCommGroup H] {t : ℕ}
    {π : A →+ H} (s : Switch π t) (b : Batches n t A) (a : NZ A) (hn : Odd n) :
    ∃ j, Hamilton j (j+1) ∧
      ∀ k, k = j ∨ k = j+1 → b.read s.perm k = a.val ∧ b.base k = a.val := by
  obtain ⟨j,h⟩ := s.reserved b a
  have enough : t ≤ n := by
    have inj : Function.Injective (fun i => b.code (a,i)) := fun i l eq =>
      congrArg Prod.snd (b.inj eq)
    simpa [ZMod.card] using Fintype.card_le_of_injective _ inj
  have hs : 3 ≤ n := by
    rw [Nat.odd_iff] at hn
    have := b.room
    omega
  exact ⟨j,consecutive j hn hs,h⟩

end
end TorsionRealization.Round.Tour
