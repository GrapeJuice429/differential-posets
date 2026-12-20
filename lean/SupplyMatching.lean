import SupplyDefs

/-!
# Simultaneous orientation of two complete matchings

Even alternating walks from `x` stay disjoint from those starting at
its mate. Comparing the two orbits gives a two-coloring that works for
both matchings, including any shared edges. We can then select the
required number of edges independently in each matching.
-/
namespace TorsionRealization
open Function Finset
open scoped Classical
noncomputable section

namespace Matching

variable {P : Type} {f g : P → P}

lemma even_walk (hf : Involutive f) (hg : Involutive g)
    (nf : ∀ x, f x ≠ x) (ng : ∀ x, g x ≠ x) (n : ℕ) (x : P) :
    (g ∘ f)^[n] x ≠ f x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (nf x).symm
  | one => exact ng (f x)
  | more n ih _ =>
    intro he
    rw [iterate_succ_apply', iterate_succ_apply] at he
    apply ih ((g ∘ f) x)
    apply hf.injective
    rw [hf]
    simpa only [comp_apply, hg _] using congrArg g he

variable [Fintype P]

def orbit (T : P → P) (x : P) : Finset P :=
  univ.filter fun y => ∃ n m : ℕ, T^[n] x = T^[m] y

lemma orbit_step (T : P → P) (x : P) : orbit T (T x) = orbit T x := by
  ext y
  simp only [orbit, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨n,m,he⟩
    exact ⟨n+1,m,he⟩
  · rintro ⟨n,m,he⟩
    refine ⟨n,m+1,?_⟩
    rw [← iterate_succ_apply, iterate_succ_apply', iterate_succ_apply', he]

lemma orbit_ne (hf : Involutive f) (hg : Involutive g)
    (nf : ∀ x, f x ≠ x) (ng : ∀ x, g x ≠ x) (x : P) :
    orbit (g ∘ f) x ≠ orbit (g ∘ f) (f x) := by
  intro h
  have hm : f x ∈ orbit (g ∘ f) x := by
    rw [h]
    exact mem_filter.mpr ⟨mem_univ _, 0, 0, rfl⟩
  obtain ⟨n,m,he⟩ := (mem_filter.mp hm).2
  have hi := hg.injective.comp hf.injective
  rcases le_total m n with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterate_add_apply] at he
    exact even_walk hf hg nf ng k x (hi.iterate m he)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iterate_add_apply] at he
    apply even_walk hf hg nf ng k (f x)
    rw [hf]
    exact hi.iterate n he.symm

lemma coloring (hf : Involutive f) (hg : Involutive g)
    (nf : ∀ x, f x ≠ x) (ng : ∀ x, g x ≠ x) :
    ∃ c : P → Bool, (∀ x, c (f x) = !c x) ∧ ∀ x, c (g x) = !c x := by
  let R := Fintype.equivFin (Finset P)
  let T := g ∘ f
  let c : P → Bool := fun x => decide (R (orbit T x) < R (orbit T (f x)))
  have hc (x : P) : c (f x) = !c x := by
    have hn := R.injective.ne (orbit_ne hf hg nf ng x)
    dsimp only [c, T]
    rw [hf]
    rcases lt_or_gt_of_ne hn with h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h, not_lt_of_ge h.le]
  refine ⟨c,hc,?_⟩
  intro x
  have h₁ : orbit T (g x) = orbit T (f x) := by
    simpa only [T, comp_apply, hf x] using orbit_step T (f x)
  have h₂ : orbit T (f (g x)) = orbit T x := by
    simpa only [T, comp_apply, hf (g x), hg x] using (orbit_step T (f (g x))).symm
  rw [← hc]
  dsimp only [c]
  rw [h₁, h₂, hf]

lemma choose_side (hf : Involutive f) {c : P → Bool} (hc : ∀ x, c (f x) = !c x)
    {m : ℕ} (hm : 2*m ≤ Fintype.card P) :
    ∃ S : Finset P, S.card = m ∧ ∀ x ∈ S, c x = true := by
  have he : hits (fun x => c x = true) = hits (fun x => ¬c x = true) := by
    apply hits.equiv (hf.toPerm _)
    intro x
    change c x = true ↔ ¬c (f x) = true
    simp [hc x]
  rw [hits.eq_card, hits.eq_card] at he
  have ht := filter_card_add_filter_neg_card_eq_card (s := univ) (fun x => c x = true)
  rw [← he, card_univ] at ht
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (s := univ.filter (fun x => c x = true))
    (show m ≤ _ from by omega)
  exact ⟨S, hs, fun _ h => (mem_filter.mp (hS h)).2⟩

end Matching

theorem routing {P : Type} [Fintype P] (f : Bool → P → P) (m : Bool → ℕ)
    (hf : ∀ i, Involutive (f i)) (hn : ∀ i p, f i p ≠ p)
    (hm : ∀ i, 2 * m i ≤ Fintype.card P) : Nonempty (Routing f m) := by
  obtain ⟨c,h₀,h₁⟩ := Matching.coloring (hf false) (hf true) (hn false) (hn true)
  let dest : Bool → P → Bool := fun i x => c x ^^ i
  have hc (i : Bool) (x : P) : dest i (f i x) = !dest i x := by
    cases i <;> simp [dest, h₀, h₁]
  choose S hS hdest using fun i => Matching.choose_side (hf i) (hc i) (hm i)
  let send : Bool → P → Bool → Prop := fun i x b => (if b then x else f i x) ∈ S i
  have hs (i : Bool) (x : P) (b : Bool) (h : send i x b) : dest i x = b := by
    cases b with
    | true => exact hdest i x h
    | false =>
      have he : dest i (f i x) = true := hdest i _ h
      rwa [hc, Bool.not_eq_true'] at he
  refine ⟨⟨send, ?_, ?_, ?_⟩⟩
  · intro i b
    rw [← hS, ← hits.member]
    cases b with
    | false => exact hits.equiv ((hf i).toPerm _) fun _ => Iff.rfl
    | true => rfl
  · intro i x b h
    cases b <;> simpa [send, hf i x] using h
  · intro i j x b b' h h'
    rw [← hs _ _ _ h, ← hs _ _ _ h']
    exact Bool.xor_right_inj.symm

end
end TorsionRealization
