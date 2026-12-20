import SpreadPartition

/-! # The presentation of the shifted star and its transport to any vertex set -/
namespace TorsionRealization.Core.Spread
open Finset
open scoped Classical
noncomputable section
variable {A X C G V : Type} [AddCommGroup A] [Fintype A] [Fintype X] [AddCommGroup G]
  {s : Rule A X} {O : Finset X} (D : Spread s O C)

omit [Fintype A] [Fintype X] in
lemma sum_live (f : A × X → G) (hz : ∀ x, f (0,x) = 0) (b : Finset (A × X)) :
    ∑ i ∈ b, f i = ∑ i ∈ b.filter (fun v => v.1 ≠ 0), f i := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  rintro ⟨a,x⟩ h k
  have he : a = 0 := by by_contra hn; exact k (mem_filter.mpr ⟨h,hn⟩)
  rw [he,hz]

lemma valid {f : A × X → G} (hz : ∀ x, f (0,x) = 0) :
    Valid D.blocks f ↔ Valid (full s) f := by
  have e (b) : (∑ i ∈ D.alter b, f i) = ∑ i ∈ b, f i := by
    rw [sum_live _ hz, sum_live _ hz b]
    congr 1
    ext i
    by_cases h : i.1 = 0
    · simp [h]
    · simp only [mem_filter,D.active h]
  constructor
  · intro h b hb
    rw [← e b]
    exact h _ (D.member hb)
  · intro h b hb
    obtain ⟨b,hf,rfl⟩ := mem_image.mp hb
    rw [e,h _ hf]

lemma labels (hs : ∑ a : A, a = 0) : Valid D.blocks Prod.fst := by
  apply (D.valid (f := Prod.fst) (fun _ => rfl)).mpr
  exact (valid_trim _ (slots A O) (f := Prod.fst) (by
    intro i hi; by_contra hn; exact hi ((mem_slots O _).mpr (.inl hn)))).mp (Core.labels s O hs)

theorem factor {f : A × X → G} (hf : Valid D.blocks f)
    (hz : ∀ x, f (0,x) = 0) (ho : 2 ≤ O.card) :
    ∃ g : A →+ G, ∀ v, f v = g v.1 := by
  apply Core.factor s O _ hz ho
  rw [trimmed,valid_trim _ _ (f := f) ?_]
  · exact (D.valid hz).mp hf
  · rintro ⟨a,x⟩ h
    have e : a = 0 := by by_contra hn; exact h ((mem_slots O _).mpr (.inl hn))
    rw [e,hz]

variable [Fintype C] {r : ℕ}
  (ha : 3 ≤ Fintype.card A) (ho : 2 ≤ O.card) (hs : ∑ a : A, a = 0)
  (hr : r = Fintype.card A * (Fintype.card X - 1)) (low : 2 * (Fintype.card C + 1) < r + 2)
  {S : Finset V} {a : V → A}

include ha ho hs hr low in
theorem transport {e : A × X → V} (he : Chart (slots A O) S e)
    (eq : ∀ i ∈ slots A O, a (e i) = i.1) :
    Local r S a (rename e D.blocks) := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < O.card by omega)
  haveI : Nonempty X := ⟨x⟩
  have pp := D.partition ha ho
  refine ⟨he.move pp,?_,?_,?_,?_⟩
  · intro v hv h
    obtain ⟨i,hi,rfl⟩ := he.cover hv
    rw [pp.reps_map he.inj hi,hr]
    exact D.live_count ha i (fun k => h ((eq i hi).trans k))
  · intro v hv h
    obtain ⟨⟨z,x⟩,hi,rfl⟩ := he.cover hv
    have h0 : z = 0 := (eq _ hi).symm.trans h
    subst z
    have hx : x ∈ O := by simpa using hi
    rw [pp.reps_map he.inj hi,D.blank_count ha hx]
    exact low
  · apply (pp.sum_rename he.inj a).mpr
    exact (pp.valid_congr (f := a ∘ e) (g := Prod.fst) eq).mpr (D.labels hs)
  · intro G _ f hf hz
    let k (i : A × X) := if i ∈ slots A O then f (e i) else 0
    have hk (i) (hi : i ∈ slots A O) : k i = f (e i) := if_pos hi
    have vk : Valid D.blocks k :=
      (pp.valid_congr (g := f ∘ e) hk).mpr ((pp.sum_rename he.inj f).mp hf)
    have zk (x : X) : k (0,x) = 0 := by
      by_cases hi : ((0 : A),x) ∈ slots A O
      · rw [hk _ hi]
        exact hz _ (he.inside hi) (eq _ hi)
      exact if_neg hi
    obtain ⟨g,hg⟩ := D.factor vk zk ho
    refine ⟨g,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := he.cover hv
    rw [eq i hi, ← hg i, hk i hi]

omit [Fintype C] in
include ha ho in
lemma transported_size {e : A × X → V} (he : Chart (slots A O) S e) :
    (rename e D.blocks).card = (full s).card := by
  have pp := D.partition ha ho
  suffices hc : (rename e D.blocks).card = D.blocks.card by
    rw [hc,blocks,card_image_of_injOn (D.inj ha)]
  apply card_image_of_injOn
  intro b hb c hc heq
  change b.image e = c.image e at heq
  ext x
  by_cases h : x ∈ slots A O
  · rw [← pp.mem_renamed he.inj hb h,← pp.mem_renamed he.inj hc h,heq]
  exact iff_of_false (fun k => h (pp.inside _ hb k)) (fun k => h (pp.inside _ hc k))

include D ha ho hs hr low in
theorem realize (hO : O.card + Fintype.card A = Fintype.card X + 1)
    (size : S.card = r+1)
    (count : ∀ b, b ≠ 0 → hits (fun v : S => a v = b) = Fintype.card X) :
    ∃ F, Local r S a F ∧ F.card = (full s).card ∧
      ∀ v ∈ S, a v = 0 → reps F v = Fintype.card C + 1 := by
  obtain ⟨e,he,eq⟩ := chart O ha hO S a (by rw [size,hr]) count
  refine ⟨_,D.transport ha ho hs hr low he eq,D.transported_size ha ho he,?_⟩
  intro v hv hz
  obtain ⟨⟨z,x⟩,hi,rfl⟩ := he.cover hv
  have h0 : z = 0 := (eq _ hi).symm.trans hz
  subst z
  rw [(D.partition ha ho).reps_map he.inj hi,D.blank_count ha (by simpa using hi : x ∈ O)]

end
end TorsionRealization.Core.Spread
