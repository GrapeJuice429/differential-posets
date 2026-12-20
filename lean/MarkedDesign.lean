import DesignProgression
import BlocksExplicit
import TorsionElementary

/- Check the design input and the universal property of a single trimmed star directly.
   The even binary dimension hypothesis in the paper suffices for the label-sum premise. -/
namespace TorsionRealization.Direct
open TorsionRealization Finset
open scoped Classical
noncomputable section

theorem arbitrary_design (d m b : ℕ) (hd : 3 ≤ d) (hm : 0 < m) :
    ∃ y : ℕ, b < y ∧ m ∣ y ∧ Design.Input d y ∧
    ∃ F : Finset (Finset (Fin (2*y+1))), (∀ a ∈ F, a.card = d) ∧
      ∀ i j, i ≠ j → ∃! a, a ∈ F ∧ i ∈ a ∧ j ∈ a := by
  obtain ⟨L,hL,step⟩ := Design.inputs d hd
  let y := L * (m * (b+1))
  have hi : b < y :=
    lt_of_lt_of_le (Nat.lt_succ_self b) ((Nat.le_mul_of_pos_left _ hm).trans
      (Nat.le_mul_of_pos_left _ hL))
  have inp := step y (by omega) (dvd_mul_right _ _)
  obtain ⟨F,hf,eq⟩ := inp.plain
  refine ⟨y,hi,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,inp,F,hf.size,?_⟩
  intro i j hij
  obtain ⟨a,ha,ia,ja⟩ := ((eq i j).mpr hij).2
  exact ⟨a,⟨ha,ia,ja⟩,fun c hc => hf.linear hij hc.1 ha hc.2.1 hc.2.2 ia ja⟩

variable {A X : Type} [AddCommGroup A] [Fintype A] [Fintype X]

theorem local_exact (s : Rule A X) (O : Finset X) (ho : 2 ≤ O.card)
    (hz : ∑ a : A, a = 0) {G : Type} [AddCommGroup G] (f : A × X → G) :
    (Valid (Core.trimmed s O) f ∧ ∀ x, f (0,x) = 0) ↔
    ∃! g : A →+ G, ∀ v : A × X, f v = g v.1 := by
  constructor
  · rintro ⟨h,h0⟩
    obtain ⟨g,hg⟩ := Core.factor s O h h0 ho
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < O.card by omega)
    refine ⟨g,hg,?_⟩
    intro a ha
    ext i
    exact (ha (i,x)).symm.trans (hg (i,x))
  · rintro ⟨g,hg,_⟩
    have he : f = g ∘ Prod.fst := funext hg
    rw [he]
    exact ⟨(Core.labels s O hz).map g,fun _ => g.map_zero⟩

abbrev Two (A : Type) [AddCommGroup A] := AddSubgroup.torsionBy A (2:ℤ)

theorem total_if_even_binary_dimension {k : ℕ}
    (e : Two A ≃+ (Fin (2*k) → ZMod 2)) : ∑ a : A, a = 0 := by
  let D := Two A
  letI : Fintype D := Fintype.ofFinite _
  have only : (∑ a : A, a) = ∑ a : D, a.val := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ D) (fun a => a)]
    have skip : ∑ a ∈ univ.filter (fun x => x ∉ D), a = 0 := by
      refine sum_involution (fun a _ => -a) (fun a _ => add_neg_cancel a) ?_ ?_
        (fun a _ => neg_neg a)
      · intro a ha _ he
        apply (mem_filter.mp ha).2
        apply AddSubgroup.torsionBy.nsmul_iff.mpr
        change -a = a at he
        change (2:ℕ) • a = 0
        rw [two_nsmul]
        exact eq_neg_iff_add_eq_zero.mp he.symm
      · intro a ha
        simp only [mem_filter,mem_univ,true_and] at ha ⊢
        exact fun hn => ha (by simpa using D.neg_mem hn)
    rw [skip,add_zero]
    exact sum_subtype _ (fun x => by simp) _
  rw [only]
  change ∑ a : D, D.subtype a = 0
  rw [← map_sum]
  suffices h : ∑ a : D, a = 0 by rw [h,map_zero]
  let f := e.trans (splitPower (ZMod 2) (two_mul k))
  apply f.injective
  rw [map_sum,map_zero]
  rw [Fintype.sum_equiv f.toEquiv f id (fun _ => rfl)]
  by_cases hk : k = 0
  · subst k
    exact Subsingleton.elim _ _
  have he : Even (Fintype.card (Fin k → ZMod 2)) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact even_two.pow_of_ne_zero hk
  exact product_total he he

end
end TorsionRealization.Direct
