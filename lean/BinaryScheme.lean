import BinaryMatching
import BlocksChart

/-!
# Transport of matching schemes

The order of the active slots is arbitrary. Only the subset on which
replication is reduced must agree with the union of the quartets.
-/
namespace TorsionRealization.Binary
open Finset
open scoped Classical
noncomputable section

variable {V A C : Type} [Fintype A]
  {S W M : Finset V} {R : Finset (Finset A)} {colors : Finset C}
  {mates : C → A → A → Prop} {full : C → Prop}

/-- Matching data on the whole coordinate type. -/
structure Scheme (R : Finset (Finset A)) (colors : Finset C)
    (mates : C → A → A → Prop) (full : C → Prop) : Prop where
  packing : Packing univ R
  symm : ∀ ⦃u⦄, u ∈ colors → ∀ ⦃i j⦄, mates u i j → mates u j i
  partner : ∀ u ∈ colors, ∀ i, ∃! j, i ≠ j ∧ mates u i j
  disjoint : ∀ ⦃u v⦄, u ∈ colors → v ∈ colors → ∀ ⦃i j⦄, i ≠ j → mates u i j → mates v i j → u = v
  single : ∀ ⦃u v⦄, u ∈ colors → v ∈ colors → full u → full v → u = v
  internal : ∀ ⦃u⦄, u ∈ colors → ∀ ⦃q⦄, q ∈ R → ∀ ⦃i j⦄, i ∈ q →
    i ≠ j → mates u i j → (j ∈ q ↔ full u)

def pull (S : Finset V) (f : V → A) (q : Finset A) := S.filter fun i => f i ∈ q

omit [Fintype A] in
lemma mem_pull {f : V → A} {i q} : i ∈ pull S f q ↔ i ∈ S ∧ f i ∈ q := mem_filter

lemma pull_chart {f : V → A} (hf : Chart S univ f) (q : Finset A) :
    (pull S f q).image f = q := by
  ext a
  constructor
  · intro e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    exact (mem_pull.mp hi).2
  · intro ha
    obtain ⟨i,hi,rfl⟩ := hf.cover (mem_univ a)
    exact mem_image_of_mem _ (mem_pull.mpr ⟨hi,ha⟩)

lemma pull_injective {f : V → A} (hf : Chart S univ f) : Function.Injective (pull S f) := by
  intro q t eq
  rw [← pull_chart hf q, eq, pull_chart hf t]

lemma pack_pull {f : V → A} (hf : Chart S univ f) (h : Packing univ R) :
    Packing S (R.image (pull S f)) := by
  constructor
  · intro b hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact filter_subset _ _
  · intro b hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    have k : Set.InjOn f ↑(pull S f q) := hf.inj.mono fun _ hi => (mem_pull.mp hi).1
    rw [← card_image_of_injOn k, pull_chart hf, h.size _ hq]
  · intro b c hb hc i ib ic
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    rw [h.separate hq ht (mem_pull.mp ib).2 (mem_pull.mp ic).2]

omit [Fintype A] in
lemma marked_pull {f : V → A} : marked (R.image (pull S f)) = pull S f (marked R) := by
  ext i
  rw [mem_marked, mem_pull, mem_marked]
  constructor
  · rintro ⟨b,hb,ib⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨hi,iq⟩ := mem_pull.mp ib
    exact ⟨hi,q,hq,iq⟩
  · rintro ⟨hi,q,hq,iq⟩
    exact ⟨_,mem_image_of_mem _ hq,mem_pull.mpr ⟨hi,iq⟩⟩

lemma slot_chart [Nonempty A] (T : Finset A) (sub : M ⊆ S) (size : S.card = Fintype.card A)
    (num : M.card = T.card) :
    ∃ f : V → A, Chart S univ f ∧ pull S f T = M := by
  let a (i : S) : Fin 2 := if i.val ∈ M then 1 else 0
  let b (i : A) : Fin 2 := if i ∈ T then 1 else 0
  have eq : hits (fun i => a i = 1) = hits (fun i => b i = 1) := by
    have h1 := hits.congr (p := fun i => a i = 1) (q := fun i : S => i.val ∈ M)
      (fun i => by simp [a])
    have h2 := hits.congr (p := fun i => b i = 1) (q := fun i => i ∈ T)
      (fun i => by simp [b])
    have hs := hits.sub S (· ∈ M)
    have he : @filter V (· ∈ M) (fun _ => Classical.propDecidable _) S = M := by
      ext i
      simp only [mem_filter]
      exact ⟨And.right,fun hi => ⟨sub hi,hi⟩⟩
    rw [he] at hs
    rw [h1, h2, hs, hits.member, num]
  obtain ⟨e,he⟩ := match_labels a b (by rw [Fintype.card_coe,size])
    (fun x hx => by
      have ex : x = 1 := by omega
      rw [ex]
      exact eq)
  let f (i) := if hi : i ∈ S then e ⟨i,hi⟩ else Classical.arbitrary A
  have fe (i) (hi : i ∈ S) : f i = e ⟨i,hi⟩ := by simp [f,hi]
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i hi j hj hij
    rw [fe i hi, fe j hj] at hij
    exact congrArg Subtype.val (e.injective hij)
  · ext u
    obtain ⟨i,rfl⟩ := e.surjective u
    exact iff_of_true (mem_image.mpr ⟨i,i.2,fe _ i.2⟩) (mem_univ _)
  · ext i
    rw [mem_pull]
    by_cases hi : i ∈ S
    · have eq := he ⟨i,hi⟩
      change (if e ⟨i,hi⟩ ∈ T then (1 : Fin 2) else 0) = (if i ∈ M then 1 else 0) at eq
      rw [fe i hi]
      by_cases hm : i ∈ M <;> by_cases ht : e ⟨i,hi⟩ ∈ T <;>
        simp [hm,ht,hi] at eq ⊢
    · exact iff_of_false (fun h => hi h.1) (fun h => hi (sub h))

lemma color_injection [Nonempty C] (size : W.card ≤ colors.card) :
    ∃ g : V → C, Set.InjOn g ↑W ∧ ∀ u ∈ W, g u ∈ colors := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥W) (β := ↥colors) (by simpa using size)
  let g (u) := if hu : u ∈ W then (e ⟨u,hu⟩).val else Classical.arbitrary C
  have ge (u) (hu : u ∈ W) : g u = e ⟨u,hu⟩ := by simp [g,hu]
  refine ⟨g,?_,fun u hu => (ge u hu).symm ▸ (e ⟨u,hu⟩).2⟩
  intro u hu v hv e'
  rw [ge u hu,ge v hv] at e'
  exact congrArg Subtype.val (e.injective (Subtype.ext e'))

namespace Scheme
variable (H : Scheme R colors mates full)
include H

lemma transfer {f : V → A} (hf : Chart S univ f) {g : V → C} (gi : Set.InjOn g ↑W)
    (gc : ∀ u ∈ W, g u ∈ colors) :
    Matching S W (R.image (pull S f)) (fun u i j => mates (g u) (f i) (f j)) (full ∘ g) := by
  constructor
  · intro u hu i j hi hj
    exact fun p => H.symm (gc _ hu) p
  · intro u hu i hi
    obtain ⟨a,⟨ne,p⟩,uniq⟩ := H.partner (g u) (gc _ hu) (f i)
    obtain ⟨j,hj,rfl⟩ := hf.cover (mem_univ a)
    refine ⟨j,⟨hj,fun e => ne (congrArg f e),p⟩,?_⟩
    rintro k ⟨hk,ik,m⟩
    exact hf.inj hk hj (uniq (f k) ⟨fun e => ik (hf.inj hi hk e),m⟩)
  · intro u v hu hv i j hi hj ij p q
    exact gi hu hv (H.disjoint (gc _ hu) (gc _ hv) (fun e => ij (hf.inj hi hj e)) p q)
  · intro u v hu hv p q
    exact gi hu hv (H.single (gc _ hu) (gc _ hv) p q)
  · intro u hu b hb i j ib hj ij p
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨hi,iq⟩ := mem_pull.mp ib
    rw [mem_pull,and_iff_right hj]
    exact H.internal (gc _ hu) hq iq (fun e => ij (hf.inj hi hj e)) p

/-- A chosen set of colors may have more elements than the outside set.
When the cardinalities coincide the number of selected quartets is exact. -/
theorem choose [Nonempty A] [Nonempty C] (sub : M ⊆ S) (size : S.card = Fintype.card A)
    (num : M.card = (marked R).card) (how : W.card ≤ colors.card) :
    ∃ R' pick, Packing S R' ∧ marked R' = M ∧ R'.card = R.card ∧ Choice S W R' pick ∧
      (W.card = colors.card → selected W R' pick = R.card * (colors.filter full).card) := by
  obtain ⟨f,hf,hm⟩ := slot_chart (marked R) sub size num
  obtain ⟨g,gi,gc⟩ := color_injection how
  have h := pack_pull hf H.packing
  have k := H.transfer hf gi gc
  have card := card_image_of_injective R (pull_injective hf)
  refine ⟨_,_,h,marked_pull.trans hm,card,k.choice h,?_⟩
  intro eq
  have image : W.image g = colors := eq_of_subset_of_card_le (by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    exact gc u hu) (by rw [card_image_of_injOn gi,eq])
  rw [Matching.selected_eq, card, ← image, filter_image, card_image_of_injOn]
  · rfl
  intro u hu v hv he
  simp only [mem_coe, mem_filter] at hu hv
  exact gi hu.1 hv.1 he

end Scheme
end
end TorsionRealization.Binary
