import BlocksCoreTrim
import BlocksRename

/-!
# Local presentation of an abelian group

Once the zero slots vanish, the transversal triples identify all copies
of each label. The same triples then imply the entire addition table.
-/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section
variable {V W G : Type} [AddCommGroup G]

def Valid (F : Finset (Finset V)) (f : V → G) : Prop := ∀ b ∈ F, ∑ i ∈ b, f i = 0

lemma valid_trim [DecidableEq V] (F : Finset (Finset V)) (S : Finset V)
    {f : V → G} (hf : ∀ i ∉ S, f i = 0) :
    Valid (F.image (· ∩ S)) f ↔ Valid F f := by
  have he (b : Finset V) : ∑ i ∈ b ∩ S, f i = ∑ i ∈ b, f i := by
    apply sum_subset inter_subset_left
    intro i hi ni
    exact hf i fun is => ni (mem_inter.mpr ⟨hi,is⟩)
  constructor
  · intro h b hb
    rw [← he]
    exact h _ (mem_image_of_mem _ hb)
  · intro h t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    rw [he, h b hb]

namespace Core
variable {A X : Type} [AddCommGroup A] [Fintype A] [Fintype X]
  (s : Rule A X) (O : Finset X)
omit [Fintype A] [Fintype X] in
lemma trio_sum (f : A × X → G) {i j} (h : Cross i j) :
    ∑ k ∈ trio s i j, f k = f i + f j + f (third s i j) := by
  simp [trio, h.ne, (h.change s).ne, h.last_ne s, add_assoc]

theorem labels (h : ∑ a : A, a = 0) : Valid (trimmed s O) Prod.fst := by
  rw [trimmed, valid_trim _ _ (f := Prod.fst) (by
    intro i hi; by_contra hn; exact hi ((mem_slots O i).mpr (.inl hn)))]
  intro b hb
  rcases (in_full s).mp hb with ⟨x,rfl⟩ | rfl | ⟨i,j,c,rfl⟩
  · rw [fiber,sum_image (fun _ _ _ _ e => congrArg Prod.fst e)]
    exact h
  · exact sum_eq_zero fun _ hi => mem_zeroes.mp hi
  · rw [trio_sum _ _ c]
    exact add_neg_cancel _

lemma cross_relation {f : A × X → G} (hf : Valid (full s) f)
    (h0 : ∀ x, f (0,x) = 0) (a b : A) {x y : X} (ne : x ≠ y) :
    f (a,x) + f (b,y) + f (-(a+b),s.op a b x y) = 0 := by
  by_cases hz : a = 0 ∧ b = 0
  · simp [hz.1, hz.2,h0]
  have hc : Cross (a,x) (b,y) := ⟨ne, not_and_or.mp hz⟩
  exact (trio_sum s f hc).symm.trans (hf _ (trio_in s hc))

lemma same_label {f : A × X → G} (hf : Valid (full s) f)
    (h0 : ∀ x, f (0,x) = 0) (a : A) (x y : X) : f (a,x) = f (a,y) := by
  by_cases h : x = y
  · rw [h]
  have he {u z : X} (ne : u ≠ z) : f (a,u) + f (-a,z) = 0 := by
    simpa [h0] using cross_relation s hf h0 a (-a) ne
  by_cases ha : a = 0
  · simp [ha,h0]
  apply add_right_cancel (b := f (-a,s.op a (-a) x y))
  exact (he (s.left_ne _ _ h).symm).trans
    (he (s.right_ne (Or.inl ha) h).symm).symm

theorem factor {f : A × X → G} (hf : Valid (trimmed s O) f)
    (h0 : ∀ x, f (0,x) = 0) (ho : 2 ≤ O.card) :
    ∃ g : A →+ G, ∀ v, f v = g v.1 := by
  have off : ∀ i ∉ slots A O, f i = 0 := by
    rintro ⟨a,x⟩ hi
    by_cases ha : a = 0
    · rw [ha, h0]
    exact (hi ((mem_slots O _).mpr (.inl ha))).elim
  rw [trimmed, valid_trim _ _ off] at hf
  obtain ⟨x,_,y,_,ne⟩ := one_lt_card.mp ho
  have add (a b : A) : f (a+b,x) = f (a,x) + f (b,x) := by
    have h := cross_relation s hf h0 a b ne
    have k := cross_relation s hf h0 (a+b) 0 ne
    rw [h0, add_zero, add_zero] at k
    rw [same_label s hf h0 b y x, same_label s hf h0 (-(a+b))
      (s.op a b x y) (s.op (a+b) 0 x y)] at h
    exact add_right_cancel (k.trans h.symm)
  exact ⟨⟨⟨fun a => f (a,x), h0 x⟩, add⟩,fun v => same_label s hf h0 v.1 v.2 x⟩

end Core
end
end TorsionRealization
