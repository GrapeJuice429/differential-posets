import SmallSaturation

/-!
# No line has both binary and ternary coordinates active at twelve

On a mixed line of size at least four, equality in the point capacity
bound would make every other active line there a pair. The two projections
would then require valences six and five, incompatible with only one mixed
line. This supplies the extra space used by the integral allocation.
-/

namespace TorsionRealization.Small
noncomputable section
open Finset
open scoped Classical

abbrev MixedLabel := ZMod 2 × ZMod 3

def bin : MixedLabel →+ ZMod 2 := AddMonoidHom.fst _ _
def ter : MixedLabel →+ ZMod 3 := AddMonoidHom.snd _ _
def mix : MixedLabel := (1, 1)

theorem mixed_direction : OddDirection bin mix := ⟨by decide, by decide⟩

theorem mixed_nonzero : ∀ x : MixedLabel, x ≠ 0 ↔ bin x ≠ 0 ∨ ter x ≠ 0 := by decide

theorem mixed_signed : ∀ x : MixedLabel, x = mix ∨ x = -mix ↔ bin x ≠ 0 ∧ ter x ≠ 0 := by decide

namespace Diagram
variable {P V B : Type} [Fintype P] [Fintype V] [Fintype B] {A : Type*} [AddCommGroup A]
  (D : Diagram 12 P V B)

theorem mixed_union (a : V → MixedLabel) (i : P) :
    D.live (bin ∘ a) i ∪ D.live (ter ∘ a) i = D.live a i := by
  ext e
  simp only [mem_union, D.mem_live, Function.comp_apply, mixed_nonzero, and_or_left]

theorem mixed_inter (a : V → MixedLabel) (i : P) :
    D.live (bin ∘ a) i ∩ D.live (ter ∘ a) i = D.signed a i mix := by
  ext e
  simp only [mem_inter, D.mem_signed, D.mem_live, Function.comp_apply, mixed_nonzero, mixed_signed]
  tauto

theorem mixed_counts (a : V → MixedLabel) (i : P) :
    D.valence (bin ∘ a) i + D.valence (ter ∘ a) i =
      D.valence a i + D.mass a i mix := by
  have h := card_union_add_card_inter (D.live (bin ∘ a) i) (D.live (ter ∘ a) i)
  rw [D.mixed_union, D.mixed_inter, D.signed_card mixed_direction.neg] at h
  exact h.symm

variable {D} {a : V → A} {i : P} {e f : V}

theorem Solution.star_mate (ha : D.Solution a) (he : e ∈ D.live a i) :
    ∃ f ∈ D.live a i, f ≠ e := by
  have hpos : 0 < D.valence a i := card_pos.mpr ⟨e, he⟩
  have h1 := ha.valence_ne_one i
  have ht : 0 < ((D.live a i).erase e).card := by
    rw [card_erase_of_mem he]
    unfold valence at *
    omega
  obtain ⟨f, hf⟩ := card_pos.mp ht
  exact ⟨f, (mem_erase.mp hf).2, (mem_erase.mp hf).1⟩

theorem Solution.line_capacity_tight (ha : D.Solution a) (he : e ∈ D.live a i)
    (hh : D.valence a i + (D.line e).card = 13)
    (hf : f ∈ D.live a i) (hne : f ≠ e) : (D.line f).card = 2 := by
  have h := ha.valence_budget i
  rw [← sum_erase_add _ _ he] at h
  have hle := single_le_sum (f := fun g => (D.line g).card - 2) (fun _ _ => Nat.zero_le _)
    (show f ∈ (D.live a i).erase e from mem_erase.mpr ⟨hne, hf⟩)
  dsimp only at hle
  have := ha.line_size (D.mem_live.mp hf).2
  omega

theorem Solution.projected_pair_at {A' : Type*} [AddCommGroup A']
    (ha : D.Solution a) (F : A →+ A') (he : e ∈ D.live (F ∘ a) i)
    (hh : D.valence a i + (D.line e).card = 13) :
    ∃ f, (F ∘ a) f ≠ 0 ∧ i ∈ D.line f ∧ (D.line f).card = 2 := by
  have hp : D.Solution (F ∘ a) := ha.map F
  obtain ⟨f, hf, hne⟩ := hp.star_mate he
  obtain ⟨hi, hf'⟩ := D.mem_live.mp hf
  exact ⟨f, hf', D.mem_line.mpr hi, ha.line_capacity_tight (D.map_live F a i he)
    hh (D.map_live F a i hf) hne⟩

theorem Solution.mixed_space {a : V → MixedLabel} (ha : D.Solution a) : D.ExtraSpace a mix := by
  intro e he hk i hi hm
  by_contra! ht
  have h0 := ha.line_valence (mem_signLines.mp he).1 hi
  have hh : D.valence a i + (D.line e).card = 13 := by omega
  obtain ⟨hb, hc⟩ := (mixed_signed _).mp (mem_signLines.mp he).2
  have hb' : e ∈ D.live (bin ∘ a) i := D.mem_live.mpr ⟨D.mem_line.mp hi, hb⟩
  have hc' : e ∈ D.live (ter ∘ a) i := D.mem_live.mpr ⟨D.mem_line.mp hi, hc⟩
  obtain ⟨f, hf, hfi, hfk⟩ := ha.projected_pair_at bin hb' hh
  obtain ⟨g, hg, hgi, hgk⟩ := ha.projected_pair_at ter hc' hh
  have h6 : 6 ≤ D.valence (bin ∘ a) i := (ha.map bin).binary_endpoint hf hfi hfk
  have h5 : 5 ≤ D.valence (ter ∘ a) i := (ha.map ter).endpoint hg hgi hgk
  have hs := D.mixed_counts a i
  omega

theorem Solution.no_mixed_line {a : V → MixedLabel} (ha : D.Solution a)
    (e : V) : bin (a e) = 0 ∨ ter (a e) = 0 := by
  by_contra! h
  exact ha.no_signed_of_double mixed_direction ha.mixed_space (by decide)
    (e := e) (mem_signLines.mpr ⟨(mixed_nonzero _).mpr (.inl h.1), (mixed_signed _).mpr h⟩)

theorem Solution.mixed_bound {a : V → ZMod 2} {b : V → ZMod 3}
    (ha : D.Solution a) (hb : D.Solution b) (i : P) :
    D.valence a i + D.valence b i ≤ 11 := by
  let c : V → MixedLabel := fun e => (a e, b e)
  have hc : D.Solution c := ha.prod hb
  have h : D.signed c i mix = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hh := (mixed_signed _).mp (D.mem_signed.mp he).2
    exact (hc.no_mixed_line e).elim hh.1 hh.2
  have h' := D.mixed_counts c i
  rw [← D.signed_card mixed_direction.neg, h, card_empty, add_zero] at h'
  exact h'.trans_le (hc.valence_bound i)

end Diagram
end
end TorsionRealization.Small
