import BlocksCoreRelations

/-!
# Matching arbitrary stars to the slot model

Only the multiplicities of the nonzero labels have to be checked.
A bijection within each fiber then takes care of all slots, including
the outside ones.
-/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section

section Matching
variable {I J A : Type} [Fintype I] [Fintype J]

lemma hits.card_fiber (f : I → A) (a : A) :
    hits (fun i => f i = a) = Fintype.card { i // f i = a } := by
  rw [eq_card, Fintype.card_subtype]

lemma hits.total [Fintype A] (f : I → A) :
    ∑ a, hits (fun i => f i = a) = Fintype.card I := by
  simp_rw [hits.card_fiber]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

lemma match_labels [Fintype A] [Zero A] (f : I → A) (g : J → A)
    (card : Fintype.card I = Fintype.card J)
    (nonzero : ∀ a, a ≠ 0 → hits (fun i => f i = a) = hits (fun j => g j = a)) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  have all (a : A) : hits (fun i => f i = a) = hits (fun j => g j = a) := by
    by_cases ha : a = 0
    · subst a
      have cut (u : A → ℕ) := add_sum_erase univ u (mem_univ (0 : A))
      have h := (hits.total f).trans (card.trans (hits.total g).symm)
      rw [← cut _, ← cut (fun a => hits (fun j => g j = a)),
        sum_congr (s₁ := univ.erase 0) rfl (fun a h => nonzero a (mem_erase.mp h).1)] at h
      exact Nat.add_right_cancel h
    exact nonzero a ha
  let e (a : A) : {i // f i = a} ≃ {j // g j = a} :=
    Fintype.equivOfCardEq (by rw [← hits.card_fiber,← hits.card_fiber,all])
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),?_⟩
  exact fun i => (e _ ⟨i,rfl⟩).2

end Matching

variable {V W A X : Type} [AddCommGroup A] [Fintype A] [Fintype X]

/-- A chart is only required to be injective on the surviving slots. -/
structure Chart (S : Finset V) (T : Finset W) (e : V → W) : Prop where
  inj : Set.InjOn e ↑S
  onto : S.image e = T

namespace Chart
variable {S : Finset V} {T : Finset W} {e : V → W} (c : Chart S T e)
include c

lemma inside {v} (hv : v ∈ S) : e v ∈ T := c.onto ▸ mem_image_of_mem e hv
lemma cover {w} (hw : w ∈ T) : ∃ v ∈ S, e v = w :=
  mem_image.mp (c.onto.symm ▸ hw)

lemma move {F : Finset (Finset V)} (h : PairPartition S F) :
    PairPartition T (rename e F) := c.onto ▸ h.map c.inj

omit c in
theorem of_equiv [Nonempty W] (φ : S ≃ T) :
    ∃ e : V → W, Chart S T e ∧ ∀ i : S, e i = φ i := by
  let e (v : V) := if h : v ∈ S then (φ ⟨v,h⟩).val else Classical.arbitrary W
  have eq (i : S) : e i = φ i := by simp [e,i.property]
  refine ⟨e,⟨?_,?_⟩, eq⟩
  · intro i hi j hj h
    have k : φ ⟨i,hi⟩ = φ ⟨j,hj⟩ := Subtype.ext <| (eq ⟨i,hi⟩).symm.trans
      (h.trans (eq ⟨j,hj⟩))
    exact congrArg Subtype.val (φ.injective k)
  · ext w
    constructor
    · intro hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact (eq ⟨i,hi⟩).symm ▸ (φ ⟨i,hi⟩).2
    · intro hw
      obtain ⟨i,hi⟩ := φ.surjective ⟨w,hw⟩
      exact mem_image.mpr ⟨i,i.2,(eq i).trans (congrArg Subtype.val hi)⟩

end Chart

namespace Core
variable (O : Finset X)

lemma multiplicity (a : A) (ha : a ≠ 0) :
    hits (fun i : slots A O => i.val.1 = a) = Fintype.card X := by
  rw [hits.sub (slots A O) (fun v => v.1 = a)]
  have he : (slots A O).filter (fun v => v.1 = a) =
      (univ : Finset X).image (fun x => (a,x)) := by
    ext ⟨b,x⟩
    by_cases hb : b = a
    · simp [hb,ha]
    · simp [hb, Ne.symm hb]
  rw [he, card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_univ]

theorem chart (ha : 3 ≤ Fintype.card A)
    (ho : O.card + Fintype.card A = Fintype.card X + 1)
    (S : Finset V) (a : V → A) (size : S.card = Fintype.card A * (Fintype.card X - 1) + 1)
    (count : ∀ b, b ≠ 0 → hits (fun v : S => a v = b) = Fintype.card X) :
    ∃ e : A × X → V, Chart (slots A O) S e ∧ ∀ i ∈ slots A O, a (e i) = i.1 := by
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < S.card by omega)
  haveI : Nonempty V := ⟨v⟩
  obtain ⟨φ,hφ⟩ := match_labels (fun i : slots A O => i.val.1) (fun i : S => a i)
    (by rw [Fintype.card_coe,Fintype.card_coe,slots_size O ha ho,size])
    (fun b hb => (multiplicity O b hb).trans (count b hb).symm)
  obtain ⟨e,he,h⟩ := Chart.of_equiv φ
  exact ⟨e,he,fun i hi => (congrArg a (h ⟨i,hi⟩)).trans (hφ ⟨i,hi⟩)⟩

end Core
end
end TorsionRealization
