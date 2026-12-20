import BinaryScheme
import BlocksFactors

/-!
# Cyclic parallel classes for even stars

With one quartet on the four finite slots 0,1,2,3, exclude the colors
1,2,4,5 and retain the color 3, which pairs the quartet internally.
-/
namespace TorsionRealization.Binary
open Finset Round
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

def paired (c : ZMod n) (x y : Point n) := color x y = c

theorem cyclic_scheme {R : Finset (Finset (Point n))} {colors : Finset (ZMod n)}
    {full : ZMod n → Prop} (odd : Odd n) (h : Packing univ R)
    (one : ∀ ⦃u v⦄, u ∈ colors → v ∈ colors → full u → full v → u = v)
    (internal : ∀ ⦃u⦄, u ∈ colors → ∀ ⦃q⦄, q ∈ R → ∀ ⦃i j⦄, i ∈ q →
      i ≠ j → paired u i j → (j ∈ q ↔ full u)) :
    Scheme R colors paired full := by
  refine ⟨h,?_,?_,?_,one,internal⟩
  · intro u hu i j e
    exact (comm j i).trans e
  · intro u hu i
    obtain ⟨j,ne,p⟩ := Round.find odd i u
    refine ⟨j,⟨ne.symm,p⟩,?_⟩
    rintro k ⟨nk,e⟩
    exact congrArg Subtype.val (Round.injective odd i (a₁ := ⟨k,nk.symm⟩)
      (a₂ := ⟨j,ne⟩) (Eq.trans e p.symm))
  · intro u v hu hv i j ne e f
    exact (Eq.symm e).trans f

theorem plain_scheme (odd : Odd n) :
    Scheme (∅ : Finset (Finset (Point n))) univ paired (fun _ => False) := by
  apply cyclic_scheme odd
  · constructor <;> simp
  · simp
  · simp

def quartet (n : ℕ) := (range 4).image fun k : ℕ => (some (k : ZMod n) : Point n)

omit [NeZero n] in
lemma mem_quartet {x : Point n} : x ∈ quartet n ↔ ∃ k : ℕ, k < 4 ∧ some (k : ZMod n) = x := by
  simp [quartet]

omit [NeZero n] in
lemma quartet_size (hn : 7 ≤ n) : (quartet n).card = 4 := by
  rw [quartet, card_image_of_injOn, card_range]
  intro k hk l hl eq
  have e := congrArg ZMod.val (Option.some.inj eq)
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hk) (by omega : 4 ≤ n)),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hl) (by omega : 4 ≤ n))] at e
  exact e

def allowed (n : ℕ) [NeZero n] : Finset (ZMod n) := univ \ {1,2,4,5}

lemma allowed_size : n - 4 ≤ (allowed n).card := by
  have b (x y z w : ZMod n) : ({x,y,z,w} : Finset (ZMod n)).card ≤ 4 := by
    have e1 := card_insert_le x ({y,z,w} : Finset (ZMod n))
    have e2 := card_insert_le y ({z,w} : Finset (ZMod n))
    have e3 := card_insert_le z ({w} : Finset (ZMod n))
    rw [card_singleton] at e3
    omega
  apply le_trans _ (le_card_sdiff _ _)
  rw [card_univ,ZMod.card]
  exact Nat.sub_le_sub_left (b _ _ _ _) _

lemma internal_color {x y : Point n} {u : ZMod n} (hu : u ∈ allowed n)
    (hx : x ∈ quartet n) (hy : y ∈ quartet n) (ne : x ≠ y) (h : paired u x y) : u = 3 := by
  obtain ⟨i,hi,rfl⟩ := mem_quartet.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_quartet.mp hy
  have ij : i ≠ j := by rintro rfl; contradiction
  change (i : ZMod n) + (j : ZMod n) = u at h
  rw [← Nat.cast_add] at h
  have hn := (mem_sdiff.mp hu).2
  rw [← h] at hn ⊢
  have range : i + j = 1 ∨ i + j = 2 ∨ i + j = 3 ∨ i + j = 4 ∨ i + j = 5 := by omega
  rcases range with e|e|e|e|e <;> simp [e] at hn ⊢

omit [NeZero n] in
lemma color_three (hn : 7 ≤ n) (odd : Odd n) {x y : Point n} (hx : x ∈ quartet n)
    (ne : x ≠ y) (h : paired 3 x y) : y ∈ quartet n := by
  obtain ⟨i,hi,rfl⟩ := mem_quartet.mp hx
  let j := 3 - i
  have hj : j < 4 := by unfold j; omega
  have ij : i + j = 3 := by unfold j; omega
  have diff : some (j : ZMod n) ≠ some (i : ZMod n) := by
    intro e
    have hh := congrArg ZMod.val (Option.some.inj e)
    rw [ZMod.val_natCast_of_lt (show j < n by omega), ZMod.val_natCast_of_lt (show i < n by omega)] at hh
    omega
  have eq : color (some (i : ZMod n)) (some (j : ZMod n)) = 3 := by
    rw [color,← Nat.cast_add,ij]
    norm_num
  exact mem_quartet.mpr ⟨j,hj,congrArg Subtype.val (Round.injective odd _
    (a₁ := ⟨_,diff⟩) (a₂ := ⟨_,ne.symm⟩) (eq.trans (Eq.symm h)))⟩

theorem quartet_scheme (hn : 7 ≤ n) (odd : Odd n) :
    Scheme {quartet n} (allowed n) paired (fun u => u = 3) := by
  apply cyclic_scheme odd
  · constructor
    · simp
    · simpa using quartet_size hn
    · intro b c hb hc i ib ic
      exact (mem_singleton.mp hb).trans (mem_singleton.mp hc).symm
  · intro u v hu hv u3 v3
    exact u3.trans v3.symm
  · intro u hu q hq i j hi ne p
    obtain rfl := mem_singleton.mp hq
    exact ⟨fun hj => internal_color hu hi hj ne p, by
      rintro rfl
      exact color_three hn odd hi ne p⟩

end
end TorsionRealization.Binary
