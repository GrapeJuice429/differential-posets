import SpecialLocalBlend

/-!
# From indexed blocks to a star

We keep the explicit row indices for counting. Having two points per row
and unique coverage of pairs proves that passing to a set of blocks loses
no rows. Finally we identify equally tagged fibers by cardinality.
-/
namespace TorsionRealization.Special
open Finset
open scoped Classical
noncomputable section

variable {V B W : Type} [Fintype V] [Fintype B] {d r : ℕ}

theorem from_rows (rows : B → Finset V) (tag : V → Tag)
    (size : ∀ b, 1 < (rows b).card)
    (one : ∀ v w, v ≠ w → together rows v w = 1)
    (edge : ∀ v, tag v = .pos ∨ tag v = .neg → 2 * through rows v = r+2)
    (low : ∀ v, tag v = .blank → 2 * through rows v < r+2)
    (three : ∀ v, tag v = .apex → 3 * through rows v = r+3)
    (valid : ∀ {A : Type} [AddCommGroup A] (a : A), d • a = 0 →
      ∀ b, (∑ v ∈ rows b, weight a (tag v)) = 0)
    (force : ∀ {A : Type} [AddCommGroup A] (f : V → A) (a : A),
      (∀ b, (∑ v ∈ rows b, f v) = 0) → (∀ v, tag v ≠ .apex → f v = weight a (tag v)) →
      ∀ v, f v = weight a (tag v)) :
    ∃ F, Local d r univ tag F := by
  let F := univ.image rows
  let g : B → F := fun b => ⟨rows b,mem_image_of_mem _ (mem_univ b)⟩
  have bij : Function.Bijective g := by
    constructor
    · intro b c e
      obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (size b)
      have eq : rows b = rows c := congrArg Subtype.val e
      exact (hits.eq_one.mp (one v w ne)).unique (y₁ := b) (y₂ := c)
        ⟨hv,hw⟩ ⟨eq ▸ hv,eq ▸ hw⟩
    · rintro ⟨b,hb⟩
      obtain ⟨c,_,rfl⟩ := mem_image.mp hb
      exact ⟨c,rfl⟩
  let e := Equiv.ofBijective g bij
  have count (v) : reps F v = through rows v :=
    (hits.equiv e (p := fun b => v ∈ rows b) (q := fun b => v ∈ b.val)
      (fun _ => Iff.rfl)).symm
  refine ⟨F,⟨?_,fun _ _ => subset_univ _,?_⟩,?_,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hb
    exact card_pos.mp (lt_trans Nat.zero_lt_one (size c))
  · intro v _ w _ ne
    exact hits.eq_one.mp ((hits.equiv e
      (p := fun b => v ∈ rows b ∧ w ∈ rows b)
      (q := fun b => v ∈ b.val ∧ w ∈ b.val) (fun _ => Iff.rfl)).symm.trans (one v w ne))
  · intro v _ h; rw [count]; exact edge v h
  · intro v _ h; rw [count]; exact low v h
  · intro v _ h; rw [count]; exact three v h
  · intro A _ a ha b hb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hb
    exact valid a ha c
  · intro A _ f a hf hv v _
    exact force f a (fun b => hf _ (g b).2) (fun x => hv x (mem_univ x)) v

theorem transfer {S : Finset W} {c : W → Tag} {tag : V → Tag}
    (size : Fintype.card V = S.card)
    (counts : ∀ k, k ≠ .blank → hits (fun v => tag v = k) = hits (fun w : S => c w = k))
    (h : ∃ F, Local d r univ tag F) :
    ∃ F, Local d r S c F := by
  letI : Fintype Tag := ⟨{.blank,.pos,.neg,.apex},by intro x; cases x <;> simp⟩
  letI : Zero Tag := ⟨.blank⟩
  obtain ⟨e,he⟩ := match_labels tag (fun w : S => c w) (size.trans (Fintype.card_coe S).symm)
    counts
  let g : V → W := fun v => e v
  have labels (v) : c (g v) = tag v := he v
  have chart : Chart univ S g := by
    refine ⟨fun x _ y _ h => e.injective (Subtype.ext h),?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      exact (e v).2
    · intro hw
      obtain ⟨v,hv⟩ := e.surjective ⟨w,hw⟩
      exact mem_image.mpr ⟨v,mem_univ _,congrArg Subtype.val hv⟩
  obtain ⟨F,hF⟩ := h
  have reps_eq (v) := hF.pp.reps_map chart.inj (mem_univ v)
  refine ⟨rename g F,chart.move hF.pp,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := chart.cover hw
    rw [labels,reps_eq]
    exact hF.edge _ hv
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := chart.cover hw
    rw [labels,reps_eq]
    exact hF.low _ hv
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := chart.cover hw
    rw [labels,reps_eq]
    exact hF.three _ hv
  · intro A _ a ha
    apply (hF.pp.sum_rename chart.inj (weight a ∘ c)).mpr
    simpa only [Function.comp_apply,labels] using hF.valid a ha
  · intro A _ f a hf hn w hw
    obtain ⟨v,hv,rfl⟩ := chart.cover hw
    rw [labels]
    refine hF.force (f ∘ g) a ((hF.pp.sum_rename chart.inj f).mp hf) ?_ v hv
    intro x hx hi
    rw [Function.comp_apply,← labels]
    exact hn _ (chart.inside hx) ((labels x).symm ▸ hi)

end
end TorsionRealization.Special
