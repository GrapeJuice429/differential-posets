import BlocksGenerators

/-!
# Selecting a prescribed quotient with one permutation

Choose a generating set of the kernel with at most ⌊log₂ |A|⌋ elements.
For each generator k use one fresh column outside the reserve. In that
column interchange x and x+k, both nonzero. These permutations preserve
every projected label. The equalities they impose kill the kernel.
-/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section
variable {A H G : Type} [AddCommGroup A] [AddCommGroup H] [AddCommGroup G]

theorem factor_onto (π : A →+ H) (onto : Function.Surjective π) (g : A →+ G)
    (ker : ∀ k, π k = 0 → g k = 0) : ∃ l : H →+ G, ∀ a, l (π a) = g a := by
  let u (h : H) := (onto h).choose
  have hu (h : H) : π (u h) = h := (onto h).choose_spec
  have eq (a b) (e : π a = π b) : g a = g b := by
    rw [← sub_eq_zero,← map_sub]
    exact ker _ (by rw [map_sub,e,sub_self])
  refine ⟨⟨⟨fun h => g (u h),ker _ (hu 0)⟩,?_⟩,fun a => eq _ _ (hu _)⟩
  intro h k
  change g (u (h+k)) = g (u h) + g (u k)
  rw [← map_add]
  exact eq _ _ (by rw [hu,map_add,hu,hu])

namespace Round
variable {t n : ℕ} (π : A →+ H)

/-- The two reserved columns are untouched. The remaining columns
synchronize a map precisely to the quotient given by π. -/
structure Switch (π : A →+ H) (t : ℕ) where
  perm : Fin t → Equiv.Perm (NZ A)
  reserve : ∀ i, i.val < 2 → perm i = Equiv.refl _
  proj : ∀ i a, π (perm i a) = π a
  kill : ∀ {G : Type} [AddCommGroup G] (g : A →+ G),
    (∀ i a, g (perm i a) = g a) → ∀ k, π k = 0 → g k = 0

section
variable [Fintype A]

private lemma translation (h : 3 ≤ Fintype.card A) (k : NZ A) :
    ∃ x y : NZ A, y.val = x.val + k.val := by
  have hl : ({0,-k.val} : Finset A).card < (univ : Finset A).card := by
    rw [card_univ,card_pair (by simpa using k.2)]
    exact h
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hl
  simp only [mem_insert, mem_singleton,not_or] at hx
  exact ⟨⟨x,hx.1⟩,⟨x+k.val,fun e => hx.2 (eq_neg_of_add_eq_zero_left e)⟩, rfl⟩

/-- Each occupied column outside the two reserved ones uses one
transposition. Only the next ⌊log₂ |A|⌋ columns are needed. -/
theorem sparse_switch (h : 3 ≤ Fintype.card A) (ht : Nat.log 2 (Fintype.card A) + 2 ≤ t) :
    ∃ s : Switch π t,
      (∀ i : Fin t, Nat.log 2 (Fintype.card A) + 2 ≤ i.val → s.perm i = Equiv.refl _) ∧
      ∀ i, s.perm i = Equiv.refl _ ∨ ∃ a b : NZ A, a ≠ b ∧ s.perm i = Equiv.swap a b := by
  obtain ⟨S,nz,gen,_,bound⟩ := generator_budget π.ker
  let nz' (k : S) : k.val ≠ 0 := fun e => nz (e ▸ k.property)
  choose x y eq using (fun k : S => translation h ⟨k,nz' k⟩)
  let pos := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let col (k : S) : Fin t :=
    ⟨(pos k).val + 2,by have := (pos k).isLt; omega⟩
  have inj : Function.Injective col := by
    intro a b e
    exact pos.injective (Fin.ext (Nat.add_right_cancel (congrArg Fin.val e)))
  let σ (i : Fin t) : Equiv.Perm (NZ A) :=
    if h : ∃ k, col k = i then Equiv.swap (x h.choose) (y h.choose) else Equiv.refl _
  have on (k : S) : σ (col k) = Equiv.swap (x k) (y k) := by
    have hp : ∃ j, col j = col k := ⟨k,rfl⟩
    simp only [σ,dif_pos hp,inj hp.choose_spec]
  have off (i : Fin t) (hi : ¬ ∃ k, col k = i) : σ i = Equiv.refl _ := dif_neg hi
  refine ⟨⟨σ,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    apply off
    rintro ⟨k,rfl⟩
    simp [col] at hi
  · intro i a
    by_cases he : ∃ k, col k = i
    · obtain ⟨k,rfl⟩ := he
      have hk : π k.val = 0 := by
        apply AddMonoidHom.mem_ker.mp
        rw [← gen]
        exact AddSubgroup.subset_closure k.property
      have eh : π (y k) = π (x k) := by rw [eq k,map_add,hk,add_zero]
      rw [on k, Equiv.swap_apply_def]
      split_ifs with hx hy
      · rw [hx,eh]
      · rw [hy,eh]
      · rfl
    rw [off i he]
    rfl
  · intro G _ g hg k hk
    have le : π.ker ≤ g.ker := by
      rw [← gen,AddSubgroup.closure_le]
      intro a ha
      let z : S := ⟨a,ha⟩
      have e := hg (col z) (x z)
      rw [on z, Equiv.swap_apply_left, eq z, map_add] at e
      exact AddMonoidHom.mem_ker.mpr (add_left_cancel (e.trans (add_zero _).symm))
    exact AddMonoidHom.mem_ker.mp (le (AddMonoidHom.mem_ker.mpr hk))
  · intro i hi
    apply off
    rintro ⟨k,rfl⟩
    have := (pos k).isLt
    dsimp [col] at hi
    omega
  · intro i
    by_cases he : ∃ k, col k = i
    · obtain ⟨k,rfl⟩ := he
      refine Or.inr ⟨x k,y k,?_,on k⟩
      intro e
      have heq := eq k
      rw [← e] at heq
      exact nz' k (add_left_cancel (heq.symm.trans (add_zero _).symm))
    exact Or.inl (off i he)

theorem bounded_switch (h : 3 ≤ Fintype.card A) (ht : Fintype.card A + 1 ≤ t) :
    ∃ s : Switch π t, ∀ i : Fin t, Fintype.card A+1 ≤ i.val → s.perm i = Equiv.refl _ := by
  have le := Nat.log_lt_self 2 (show Fintype.card A ≠ 0 by omega)
  obtain ⟨s,hs,_⟩ := sparse_switch π h (show Nat.log 2 (Fintype.card A) + 2 ≤ t by omega)
  exact ⟨s,fun i hi => hs i (by omega)⟩

theorem switching (h : 3 ≤ Fintype.card A) (ht : Fintype.card A + 1 ≤ t) :
    Nonempty (Switch π t) := ⟨(bounded_switch π h ht).choose⟩

end

namespace Switch
variable {π} (s : Switch π t) (b : Batches n t A)

lemma read_proj (j : ZMod n) : π (b.read s.perm j) = π (b.base j) := by
  by_cases h : ∃ z, b.code z = j
  · obtain ⟨z,rfl⟩ := h
    rw [b.on_code,b.base_on]
    exact s.proj _ _
  rw [b.unused h, Batches.base,b.unused h]

lemma reserved (a : NZ A) :
    ∃ j : ZMod n, ∀ k, k = j ∨ k = j+1 →
      b.read s.perm k = a.val ∧ b.base k = a.val := by
  let i : Fin t := ⟨0,lt_of_lt_of_le (by decide) b.room⟩
  let i' : Fin t := ⟨1,b.room⟩
  have h (l : Fin t) (hl : l.val < 2) :
      b.read s.perm (b.code (a,l)) = a.val ∧ b.base (b.code (a,l)) = a.val := by
    rw [b.on_code, b.base_on]
    simp [s.reserve _ hl]
  refine ⟨b.code (a,i),?_⟩
  rintro k (rfl|rfl)
  · exact h i (by simp [i])
  · rw [show b.code (a,i) + 1 = b.code (a,i') from (b.adj a).symm]
    exact h i' (by simp [i'])

end Switch
end Round
end
end TorsionRealization
