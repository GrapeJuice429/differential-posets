import BinaryRound
import BinarySpecial

/-!
# Binary star templates

A template applies to any star with the given numbers of designated and
marked slots. It records the saving in rank three, the replication bounds
needed for gluing, and the presentation after the other slots vanish.
-/
namespace TorsionRealization.Binary
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {T S M W : Finset V} {R : Finset (Finset V)} {pick : V → Finset V → Prop}

structure Local (T S M : Finset V) (F : Finset (Finset V)) : Prop where
  parts : PairPartition T F
  slot : ∀ i ∈ S, reps F i + (if i ∈ M then 2 else 0) = S.card - 1
  out : ∀ i ∈ T, i ∉ S → reps F i ≤ 1 + S.card / 2
  parity : ∀ b ∈ F, Even (b ∩ S).card
  collapse : ∀ {A : Type} [AddCommGroup A] (a : V → A),
    (∀ i ∈ T, i ∉ S → a i = 0) → (∀ b ∈ F, ∑ i ∈ b, a i = 0) →
    ∃ x : A, x + x = 0 ∧ ∀ i ∈ S, a i = x

theorem Choice.local_family (c : Choice S W R pick) (p : Packing S R) (d : Disjoint S W)
    (nw : W.Nonempty) (room : 3 ≤ S.card) (spare : 4 * R.card + 2 ≤ S.card) :
    Local (S ∪ W) S (marked R) (family S W R pick) := by
  refine ⟨c.parts p d nw,fun _ hi => p.slot_reps d hi,?_,
    fun _ hb => p.parity d hb,?_⟩
  · intro i hi no
    exact c.outside_reps p d ((mem_union.mp hi).resolve_left no)
  · intro A _ a out rel
    have hz (i) (hi : i ∈ W) := out i (mem_union_right S hi) (disjoint_right.mp d hi)
    exact p.collapse a (p.lift_relations d a hz rel) room spare

def Template (r s m k : ℕ) : Prop :=
  ∀ {V : Type} {T S M : Finset V}, M ⊆ S → S ⊆ T → T.card = r + 1 → S.card = s → M.card = m →
    ∃ F : Finset (Finset V), Local T S M F ∧ saving F = k

def saved (r s q d : ℕ) := (s * r + 2 * (r - s) - 6 * q - 2 * d) / 2

variable {r s m k d : ℕ}

theorem Template.of_scheme {A C : Type} [Fintype A] [Nonempty A] [Nonempty C]
    {R : Finset (Finset A)} {colors : Finset C} {mates : C → A → A → Prop} {full : C → Prop}
    (H : Scheme R colors mates full)
    (size : s = Fintype.card A) (room : 3 ≤ s) (spare : 4 * R.card + 2 ≤ s)
    (small : s ≤ r) (mark : m = 4 * R.card) (how : r + 1 - s ≤ colors.card)
    (num : R.card = 0 ∧ d = 0 ∨ r + 1 - s = colors.card ∧ R.card * (colors.filter full).card = d)
    (cost : saved r s R.card d = k) : Template r s m k := by
  intro V T S M sub inside tcard scard mcard
  let W := T \ S
  have dis : Disjoint S W := disjoint_sdiff_self_right
  have union : S ∪ W = T := union_sdiff_of_subset inside
  have wc : W.card = r + 1 - s := by rw [show W = _ from rfl, card_sdiff_of_subset inside,tcard,scard]
  have nw := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨R',pick,p,hm,rc,c,exact_num⟩ := H.choose sub (scard.trans size)
    (mcard.trans (mark.trans ((Nat.mul_comm _ _).trans H.packing.marked_card.symm)))
    (wc.trans_le how)
  have seleq : selected W R' pick = d := by
    rcases num with ⟨n,z⟩|⟨n,z⟩
    · rw [card_eq_zero.mp (rc.trans n), selected_empty,z]
    · exact (exact_num (wc.trans n)).trans z
  refine ⟨family S W R' pick, ?_,?_⟩
  · rw [← hm]
    have hl := c.local_family p dis nw (by omega) (by omega)
    rwa [union] at hl
  · have eq := c.saving_eq p dis nw
    rw [rc,seleq,union,tcard,scard,wc,Nat.add_sub_cancel] at eq
    rw [← cost,saved]
    omega

lemma Template.empty (r : ℕ) : Template r 0 0 r := by
  intro V T S M sub inside size sc mc
  obtain rfl := card_eq_zero.mp sc
  have ht := card_pos.mp (show 0 < T.card by omega)
  refine ⟨{T},⟨?_,by simp,?_,?_,?_⟩,by simp [saving,size]⟩
  · apply PairPartition.build
    · simpa
    · simp
    · intro i hi j hj ne
      exact ⟨T,mem_singleton_self _,hi,hj⟩
    · intro i j ne b c hb hc
      exact fun _ _ _ _ => (mem_singleton.mp hb).trans (mem_singleton.mp hc).symm
  · intro i hi _
    rw [reps_eq_card]
    apply le_trans (card_le_card (show pencil {T} i ⊆ {T} from fun _ hb => (mem_pencil.mp hb).1))
    simp
  · intro b hb
    simp
  · intro A _ a out rel
    exact ⟨0,zero_add _,by simp⟩

lemma Template.regular (even : Even s) (room : 4 ≤ s) (small : s ≤ r)
    (how : r + 1 - s ≤ s - 1) : Template r s 0 (saved r s 0 0) := by
  let n := s - 1
  haveI : NeZero n := ⟨by unfold n; omega⟩
  have odd : Odd n := by rw [Nat.odd_iff]; rw [Nat.even_iff] at even; unfold n; omega
  apply Template.of_scheme (d := 0) (plain_scheme odd)
  · simp [Round.Point,n]
    omega
  · omega
  · simp; omega
  · exact small
  · simp
  · simpa using how
  · exact .inl ⟨card_empty, rfl⟩
  · simp

lemma allowed_exact {n : ℕ} [NeZero n] (hn : 7 ≤ n) :
    (allowed n).card = n - 4 ∧
    (@filter _ (fun u : ZMod n => u = 3) (fun _ => Classical.propDecidable _) (allowed n)).card = 1 := by
  let f : ℕ → ZMod n := Nat.cast
  let B : Finset ℕ := {1,2,4,5}
  have bound (k) (hk : k ∈ B) : k < n := by
    simp only [B,mem_insert,mem_singleton] at hk
    omega
  have inj : Set.InjOn f ↑B := by
    intro k hk j hj e
    have v := congrArg ZMod.val e
    rw [show f k = (k : ZMod n) from rfl, show f j = (j : ZMod n) from rfl,
      ZMod.val_natCast_of_lt (bound _ hk), ZMod.val_natCast_of_lt (bound _ hj)] at v
    exact v
  have im : B.image f = ({1,2,4,5} : Finset (ZMod n)) := by simp [B,f]
  have three : (3 : ZMod n) ∈ allowed n := by
    rw [allowed,mem_sdiff,← im]
    refine ⟨mem_univ _,?_⟩
    intro he
    obtain ⟨k,hk,e⟩ := mem_image.mp he
    have v := congrArg ZMod.val e
    rw [show f k = (k : ZMod n) from rfl, show (3 : ZMod n) = ((3 : ℕ) : ZMod n) by norm_num,
      ZMod.val_natCast_of_lt (bound _ hk), ZMod.val_natCast_of_lt (show 3 < n by omega)] at v
    rw [v] at hk
    exact (by decide : 3 ∉ ({1,2,4,5} : Finset ℕ)) hk
  constructor
  · rw [allowed,← im,card_sdiff_of_subset (subset_univ _), card_univ,ZMod.card,
      card_image_of_injOn inj,show B.card = 4 by decide]
  · apply card_eq_one.mpr
    refine ⟨3,?_⟩
    ext u
    simp only [mem_filter,mem_singleton]
    exact ⟨And.right,by rintro rfl; exact ⟨three,rfl⟩⟩

lemma Template.single (even : Even s) (room : 8 ≤ s) (small : s ≤ r)
    (how : r + 1 - s = s - 5) : Template r s 4 (saved r s 1 1) := by
  let n := s - 1
  have hn : 7 ≤ n := by unfold n; omega
  haveI : NeZero n := ⟨by omega⟩
  have odd : Odd n := by rw [Nat.odd_iff]; rw [Nat.even_iff] at even; unfold n; omega
  have e : r + 1 - s = (allowed n).card := by rw [(allowed_exact hn).1]; unfold n; omega
  apply Template.of_scheme (d := 1) (quartet_scheme hn odd)
  · simp [n]
    omega
  · omega
  · simpa using (show 4 * 1 + 2 ≤ s by omega)
  · exact small
  · simp
  · exact e.le
  · exact .inr ⟨e, by rw [card_singleton,one_mul]; exact (allowed_exact hn).2⟩
  · simp

lemma Template.high : Template 12 10 8 56 := by
  apply Template.of_scheme (d := 0) high_scheme
  · simp
  · decide
  · decide
  · decide
  · decide
  · simp
  · right
    simp
  · decide

lemma Template.low : Template 12 8 4 48 := by
  apply Template.of_scheme (d := 1) low_scheme
  · simp
  · decide
  · decide
  · decide
  · decide
  · simp
  · right
    constructor
    · simp
    · have hh : (@filter (Fin 5) (fun u => u = 4) (fun u => Classical.propDecidable _) univ) = {4} := by
        ext u
        simp
      rw [hh]
      decide
  · decide

end
end TorsionRealization.Binary
