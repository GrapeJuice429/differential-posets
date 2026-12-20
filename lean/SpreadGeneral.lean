import SpreadGeneralCounts

/-!
# The general shifted star of §2.2

The shifts may be any distinct nonzero vectors of the required number.
First keep the actual affine spread on the slots, then transport it
to arbitrary vertices with the prescribed nonzero label counts.
-/

namespace TorsionRealization.Core.Lines
open Direct Finset
open scoped Classical
noncomputable section

variable {A V : Type} [AddCommGroup A] {r : ℕ} {S : Finset V} {a : V → A}
    {F : Finset (Finset V)}

/-- The block relations and the vanishing of the outside vertices
present A via the given labels. -/
def Presents (S : Finset V) (a : V → A) (F : Finset (Finset V)) : Prop :=
  ∀ {G : Type} [AddCommGroup G] (f : V → G),
    (Valid F f ∧ ∀ v ∈ S, a v = 0 → f v = 0) ↔
      ∃! g : A →+ G, ∀ v ∈ S, f v = g (a v)

theorem presents (L : Local r S a F) {t : ℕ} (ht : 0 < t)
    (count : ∀ b, b ≠ 0 → hits (fun v : S => a v = b) = t) :
    Presents S a F := by
  intro G _ f
  constructor
  · rintro ⟨hf,hz⟩
    obtain ⟨g,hg⟩ := L.universal f hf hz
    refine ⟨g,hg,?_⟩
    intro u hu
    ext b
    by_cases hb : b = 0
    · rw [hb,map_zero,map_zero]
    obtain ⟨v,hv⟩ : ∃ v : S, a v = b := by
      by_contra! hn
      exact ht.ne' ((count _ hb).symm.trans (hits.eq_zero.mpr hn))
    rw [← hv,← hu _ v.property,← hg _ v.property]
  rintro ⟨g,hg,_⟩
  refine ⟨(L.pp.valid_congr (g := g ∘ a) hg).mpr (L.valid.map g),?_⟩
  intro v hv hz
  rw [hg _ hv,hz,map_zero]

lemma active_count (L : Local r S a F) (v : V) (hv : v ∈ S) (hz : a v ≠ 0) :
    reps F v = 1 + r/2 := by
  have := L.sat v hv hz
  omega

variable [Fintype A] {k j : ℕ} (e : Two A ≃+ (Fin (2*k) → ZMod 2))
    (ha : 3 ≤ Fintype.card A) (ht : Fintype.card A + 1 ≤ 3^j)
    (O : Finset (Ternary j)) (h0 : 0 ∉ O) (hO : O.card = 3^j - Fintype.card A + 1)

include e ha ht hO in
/-- On the original grid every active pair is covered once. Each
outside vertex uses its specified shift, with the count in (2). -/
theorem shifted :
    ∃ (K : Type) (_ : Fintype K) (p : Pack A K),
      let B := (p.affineSpread O h0).blocks
      Fintype.card K = classes A ∧
      Local (parameter A j) (slots A O) Prod.fst B ∧
      (∀ d ∈ O, reps B (0,d) = outsideCount A j) ∧
      Presents (slots A O) Prod.fst B := by
  obtain ⟨K,fK,p,hK,hc,low⟩ := large_pack e ht
  let D := p.affineSpread O h0
  have hid : Chart (slots A O) (slots A O) id := ⟨Set.injOn_id _,by simp⟩
  have L : Local (parameter A j) (slots A O) Prod.fst D.blocks := by
    have h := D.transport (a := Prod.fst) ha (by omega) (total_if_even_binary_dimension e)
      (by rw [card_ternary]; rfl) low hid (fun _ _ => rfl)
    simpa [rename] using h
  refine ⟨K,fK,p,hK,L,fun d hd => (D.blank_count ha hd).trans hc,?_⟩
  exact presents L Fintype.card_pos (multiplicity O)

include e ha ht h0 hO in
/-- The shifted construction on a star with arbitrary vertex names.
Local supplies saturation, strict slack, pair partition and label sums.
The final equivalence also gives uniqueness of every factorization. -/
theorem star (size : S.card = parameter A j + 1)
    (count : ∀ b, b ≠ 0 → hits (fun v : S => a v = b) = 3^j) :
    ∃ B, Local (parameter A j) S a B ∧
      B.card = (full (A := A) (affine j).rule).card ∧
      (∀ v ∈ S, a v = 0 → reps B v = outsideCount A j) ∧
      (∀ v ∈ S, a v ≠ 0 → reps B v = 1 + parameter A j / 2) ∧
      Presents S a B := by
  obtain ⟨K,fK,p,_,hc,low⟩ := large_pack e ht
  obtain ⟨B,L,hB,out⟩ := (p.affineSpread O h0).realize ha (by omega)
    (total_if_even_binary_dimension e) (by rw [card_ternary]; rfl) low
    (by rw [card_ternary]; omega) size (by rw [card_ternary]; exact count)
  exact ⟨B,L,hB,fun _ hv hz => (out _ hv hz).trans hc,active_count L,
    presents L (by positivity : 0 < 3^j) count⟩

end
end TorsionRealization.Core.Lines
