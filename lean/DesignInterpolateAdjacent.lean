import DesignGDDTools

/-!
# Consecutive group counts by deleting a point

The blocks through a point partition the other vertices into groups of
size `d-1`. All remaining blocks cover exactly the pairs between groups.
-/

noncomputable section
namespace TorsionRealization.Design
open Finset Function
open scoped Classical

theorem GDD.of_complete {d k v : ℕ} (hd : 1 < d) (hv : v = k*(d-1))
    (h : Has d (fun x y : Fin (v+1) => x ≠ y)) : GDD.Uniform d k (d-1) := by
  obtain ⟨F,hF,hS⟩ := h
  let p : Fin (v+1) := 0
  let J := F.filter fun b => p ∈ b
  have size (j : J) : Fintype.card (j.val.erase p) = d-1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp j.property
    rw [Fintype.card_coe,card_erase_of_mem h₂,hF.size _ h₁]
  let e (j : J) := (Fintype.equivFinOfCardEq (size j)).symm
  let f (x : J × Fin (d-1)) := (e x.1 x.2).val
  have hf (x) : f x ≠ p ∧ f x ∈ x.1.val := mem_erase.mp (e x.1 x.2).property
  have group (x) {b} (hb : b ∈ F) (hp : p ∈ b) (hx : f x ∈ b) : x.1.val = b :=
    hF.linear (hf x).1 (mem_filter.mp x.1.property).1 hb (hf x).2
      (mem_filter.mp x.1.property).2 hx hp
  have inj : Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    obtain rfl : i = j := Subtype.ext (group (i,a) (mem_filter.mp j.property).1
      (mem_filter.mp j.property).2 (he.symm ▸ (hf (j,b)).2))
    exact Prod.ext rfl ((e i).injective (Subtype.ext he))
  have onto (y) (hy : y ≠ p) : ∃ x, f x = y := by
    obtain ⟨_,b,hb,hy',hp⟩ := (hS _ _).mpr hy
    let j : J := ⟨b,mem_filter.mpr ⟨hb,hp⟩⟩
    obtain ⟨a,ha⟩ := (e j).surjective ⟨y,mem_erase.mpr ⟨hy,hy'⟩⟩
    exact ⟨(j,a),congrArg Subtype.val ha⟩
  have count : Fintype.card J = k := by
    have hc : (univ : Finset (J × Fin (d-1))).card = (univ.erase p).card := by
      apply card_bij (fun x _ => f x)
      · exact fun x _ => mem_erase.mpr ⟨(hf x).1,mem_univ _⟩
      · exact fun _ _ _ _ he => inj he
      · intro y hy
        obtain ⟨x,rfl⟩ := onto y (mem_erase.mp hy).1
        exact ⟨x,mem_univ _,rfl⟩
    rw [card_erase_of_mem (mem_univ p),card_univ,card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Nat.succ_sub_one] at hc
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d-1) (hc.trans hv)
  let B := F.filter fun b => p ∉ b
  let S (b : B) := univ.filter fun x => f x ∈ b.val
  have mem (x) (b : B) : x ∈ S b ↔ f x ∈ b.val := by simp [S]
  have card (b : B) : (S b).card = d := by
    refine Eq.trans ?_ (hF.size _ (mem_filter.mp b.property).1)
    apply card_bij (fun x _ => f x)
    · exact fun x hx => (mem x b).mp hx
    · exact fun _ _ _ _ he => inj he
    · intro y hy
      obtain ⟨x,rfl⟩ := onto y (fun he => (mem_filter.mp b.property).2 (he ▸ hy))
      exact ⟨x,(mem x b).mpr hy,rfl⟩
  apply GDD.of_card count (Fintype.card_fin _)
  have cover := Has.collect (fun b => Has.single _ (card b)) (fun b c x y hx hy =>
    Subtype.ext (hF.linear (inj.ne hx.1) (mem_filter.mp b.property).1
      (mem_filter.mp c.property).1 ((mem x b).mp hx.2.1) ((mem y b).mp hx.2.2)
      ((mem x c).mp hy.2.1) ((mem y c).mp hy.2.2)))
  apply cover.mono_eq
  intro x y
  constructor
  · rintro ⟨b,hne,hx,hy⟩ he
    have eq := hF.linear (inj.ne hne) (mem_filter.mp b.property).1
      (mem_filter.mp y.1.property).1 ((mem _ _).mp hx) ((mem _ _).mp hy)
      (he ▸ (hf x).2) (hf y).2
    exact (mem_filter.mp b.property).2 (eq.symm ▸ (mem_filter.mp y.1.property).2)
  · intro ne
    have hxy : x ≠ y := fun he => ne (congrArg Prod.fst he)
    obtain ⟨_,b,hb,hx,hy⟩ := (hS _ _).mpr (inj.ne hxy)
    have hp : p ∉ b := fun h => ne (Subtype.ext ((group x hb h hx).trans (group y hb h hy).symm))
    exact ⟨⟨b,mem_filter.mpr ⟨hb,hp⟩⟩,hxy,(mem _ _).mpr hx,(mem _ _).mpr hy⟩

theorem adjacent_of_complete {d v : ℕ} (hd : 3 ≤ d) (hv : 0 < v) (dv : d-1 ∣ v)
    (h : Has d (fun x y : Fin (v+1) => x ≠ y))
    (h' : Has d (fun x y : Fin (v+d) => x ≠ y)) :
    ∃ k : ℕ, 0 < k ∧ GDD.Uniform d k (d-1) ∧ GDD.Uniform d (k+1) (d-1) := by
  obtain ⟨k,hk⟩ := dv
  rw [Nat.mul_comm] at hk
  rw [show v+d = v+(d-1)+1 by omega] at h'
  refine ⟨k,Nat.pos_of_mul_pos_right (hk ▸ hv : 0 < k*(d-1)),
    GDD.of_complete (by omega) hk h,GDD.of_complete (by omega) ?_ h'⟩
  rw [Nat.succ_mul,← hk]

end TorsionRealization.Design
