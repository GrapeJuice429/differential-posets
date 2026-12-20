import DesignFieldVariance

/-!
# Prescribing all the difference colors of a finite configuration

After embedding a subset s, every unused vertex still has at least
q/(2J)^|s| available images. The sparse-neighborhood bound allows
one more image to be chosen while maintaining this invariant.
-/

noncomputable section
namespace TorsionRealization.Design.Palette
open Finset
open scoped Classical
variable {F C V : Type} [Field F] [Fintype F] [Fintype C] [Nonempty C] [Fintype V]
    (P : Palette F C)

def bound (V C : Type) [Fintype V] [Fintype C] : ℕ :=
  (2*Fintype.card C)^Fintype.card V *
    (Fintype.card V * (8 * Fintype.card C ^ 2 * (2*Fintype.card C)^Fintype.card V))

theorem choose_source (s : Finset V) (B : V → Finset F) (c : V → C)
    (hq : bound V C < Fintype.card F)
    (h : ∀ j ∉ s, Fintype.card F ≤ (2*Fintype.card C)^s.card * (B j).card)
    {i : V} (hi : i ∉ s) :
    ∃ z ∈ B i, ∀ j ∉ s, (B j).card ≤ 2*Fintype.card C * (P.neighbors (B j) z (c j)).card := by
  let K := (2*Fintype.card C)^Fintype.card V
  let L := 8 * Fintype.card C^2 * K
  have hk : (2*Fintype.card C)^s.card ≤ K :=
    Nat.pow_le_pow_right (by positivity) (card_le_univ s)
  have hl (j : V) (hj : j ∉ s) : Fintype.card F ≤ K * (B j).card :=
    (h j hj).trans (Nat.mul_le_mul_right _ hk)
  let badSet := fun j => P.bad (B j) (c j)
  have hb (j : V) (hj : j ∈ univ \ s) : (badSet j).card ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := F))
    calc
      _ ≤ (badSet j).card * (K * (B j).card) :=
        Nat.mul_le_mul_left _ (hl j (mem_sdiff.mp hj).2)
      _ = ((badSet j).card * (B j).card) * K := by ring
      _ ≤ (8 * Fintype.card C ^ 2 * Fintype.card F) * K :=
        Nat.mul_le_mul_right _ (P.bad_bound _ _)
      _ = L * Fintype.card F := by unfold L; ring
  have hs : ((univ \ s).biUnion badSet).card ≤ Fintype.card V * L :=
    (card_biUnion_le_card_mul _ _ _ hb).trans (Nat.mul_le_mul_right _ (card_le_univ _))
  have hi' : Fintype.card V * L < (B i).card := by
    by_contra! hn
    exact hq.not_ge ((hl _ hi).trans (Nat.mul_le_mul_left _ hn))
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt hi')
  refine ⟨z,hz,fun j hj => le_of_not_gt ?_⟩
  intro hp
  exact hn (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,
    mem_filter.mpr ⟨mem_univ _,hp⟩⟩)

variable (c : V → V → C)

def candidates (s : Finset V) (e : V → F) (i : V) : Finset F :=
  univ.filter fun z => ∀ j ∈ s, P.Adj z (e j) (c i j)

omit [Nonempty C] in
theorem candidates_insert {s : Finset V} {i : V} (hi : i ∉ s)
    (e : V → F) (z : F) (j : V) :
    P.candidates c (insert i s) (Function.update e i z) j =
      P.neighbors (P.candidates c s e j) z (c j i) := by
  ext x
  simp only [candidates,neighbors,mem_filter,mem_univ,true_and,forall_mem_insert,
    Function.update_self]
  have hs (k) (hk : k ∈ s) : Function.update e i z k = e k :=
    Function.update_of_ne (fun he : k = i => hi (he ▸ hk)) _ _
  have he : P.Adj x z (c j i) ↔ P.Adj z x (c j i) := by
    rw [Adj,Adj,P.color_swap x z,ne_comm]
  rw [and_comm,he]
  exact and_congr (forall_congr' fun k => forall_congr' fun hk => by rw [hs k hk]) Iff.rfl

theorem partial_embedding (hsym : ∀ i j, c i j = c j i)
    (hq : bound V C < Fintype.card F) (s : Finset V) :
    ∃ e : V → F,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.Adj (e i) (e j) (c i j)) ∧
      ∀ i ∉ s, Fintype.card F ≤ (2*Fintype.card C)^s.card * (P.candidates c s e i).card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp [candidates]⟩
  | insert i s hi ih =>
    obtain ⟨e,he,hl⟩ := ih
    obtain ⟨z,hz,hb⟩ := P.choose_source s (P.candidates c s e) (fun j => c j i) hq hl hi
    let e' := Function.update e i z
    have hself : e' i = z := Function.update_self _ _ _
    have hold (j) (hj : j ∈ s) : e' j = e j :=
      Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
    have hit (j) (hj : j ∈ s) : P.Adj z (e j) (c i j) := (mem_filter.mp hz).2 j hj
    refine ⟨e',?_,?_⟩
    · intro j hj k hk hne
      rcases mem_insert.mp hj with jh|js <;> rcases mem_insert.mp hk with kh|ks
      · exact (hne (jh.trans kh.symm)).elim
      · rw [jh,hself,hold _ ks]
        exact hit _ ks
      · rw [kh,hold _ js,hself,hsym]
        have h := hit _ js
        exact ⟨h.1.symm,(P.color_swap _ _).trans h.2⟩
      rw [hold _ js,hold _ ks]
      exact he _ js _ ks hne
    intro j hj
    have hjs : j ∉ s := fun h => hj (mem_insert_of_mem h)
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc,P.candidates_insert c hi]
    exact (hl j hjs).trans (Nat.mul_le_mul_left _ (hb j hjs))

/-- An arbitrary prescribed symmetric coloring of the pairs embeds. -/
theorem embed (hsym : ∀ i j, c i j = c j i) (hq : bound V C < Fintype.card F) :
    ∃ e : V ↪ F, ∀ i j, i ≠ j → P.color (e i - e j) = c i j := by
  obtain ⟨e,he,_⟩ := P.partial_embedding c hsym hq univ
  have hi : Function.Injective e := fun i j h =>
    by_contra fun hne => (he _ (mem_univ _) _ (mem_univ _) hne).1 h
  exact ⟨⟨e,hi⟩,fun i j h => (he i (mem_univ _) j (mem_univ _) h).2⟩

end TorsionRealization.Design.Palette
