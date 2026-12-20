import DesignResidueJoin

/-!
# The finite boundary for residue seeds

Take enough copies of the hole to form transversal rows of length
`d-1`. Each row and the spare point form a clique. The other pairs,
after removing the prescribed holes, satisfy both divisibility tests.
-/

noncomputable section
namespace TorsionRealization.Design.Residue
open Function Finset
open scoped Classical

variable {I K A B J : Type} {d : ℕ}

namespace Rim

/-- Shift the copy index by the position in its row. -/
def key [AddCommGroup K] (e : I ≃ A × Fin (d-1)) (j : Fin (d-1) ↪ K)
    (x : K × I) : K × A := (x.1 + j (e x.2).2,(e x.2).1)

variable [Fintype K] [Fintype I] [AddCommGroup K]
    (e : I ≃ A × Fin (d-1)) (j : Fin (d-1) ↪ K)

omit [Fintype K] [Fintype I] in
lemma separate {x y : K × I} (h : key e j x = key e j y) (hx : x.1 = y.1) : x = y := by
  obtain ⟨a,b⟩ := Prod.mk.inj h
  rw [hx] at a
  exact Prod.ext hx (e.injective (Prod.ext b (j.injective (add_left_cancel a))))

lemma length (u : K × A) : hits (fun x => u = key e j x) = d-1 := by
  rw [hits.eq_card,← Finset.card_fin (d-1)]
  apply card_bij (fun x _ => (e x.2).2)
  · exact fun _ _ => mem_univ _
  · intro x hx y hy he
    have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    apply separate e j h
    have a := (Prod.mk.inj h).1
    rw [he] at a
    exact add_right_cancel a
  · intro b _
    refine ⟨(u.1 - j b,e.symm (u.2,b)),?_,?_⟩
    · simp [key]
    · simp

/-- Each fiber, together with the shared extra point, gives one block. -/
lemma star [Fintype B] [Fintype J] (hd : 3 ≤ d) (c : B → J)
    (size : ∀ i : J, hits (fun x => i = c x) = d-1) :
    Has d (cap Unit (fun x y => x ≠ y ∧ c x = c y)) := by
  let S (i : J) : Finset (Unit ⊕ B) :=
    insert (.inl ()) ((univ.filter fun x => i = c x).map Embedding.inr)
  have card (i) : (S i).card = d := by
    unfold S
    rw [card_insert_of_notMem (by simp),card_map,← hits.eq_card,size]
    omega
  have mem (i : J) (x : B) : Sum.inr x ∈ S i ↔ i = c x := by simp [S]
  have spare (i : J) (x : Unit) : Sum.inl x ∈ S i := by simp [S]
  have sep : ∀ i j : J, ∀ x y, (x ≠ y ∧ x ∈ S i ∧ y ∈ S i) →
      (x ≠ y ∧ x ∈ S j ∧ y ∈ S j) → i = j := by
    rintro i j (x|x) (y|y) hi hj
    · exact (hi.1 (congrArg _ (Subsingleton.elim _ _))).elim
    · exact ((mem _ _).mp hi.2.2).trans ((mem _ _).mp hj.2.2).symm
    · exact ((mem _ _).mp hi.2.1).trans ((mem _ _).mp hj.2.1).symm
    · exact ((mem _ _).mp hi.2.1).trans ((mem _ _).mp hj.2.1).symm
  apply (Has.collect (fun i => Has.single _ (card i)) sep).mono_eq
  rintro (x|x) (y|y) <;> simp [cap.eq_1,cap.eq_2,cap.eq_3,mem,spare]

end Rim

namespace Rim
variable [Fintype K] [Fintype I] {R : I → I → Prop} (c : K × I → J)

def rest (R : I → I → Prop) (x y : K × I) := c x ≠ c y ∧ ¬copies K R x y

lemma admissible (hw : d*(d-1) ∣ Fintype.card I) (hr : Admissible d R)
    (size : ∀ i : J, hits (fun x => i = c x) = d-1)
    (dis : ∀ x y, c x = c y → copies K R x y → False) :
    Admissible d (rest c R) := by
  have mass : d*(d-1) ∣ Fintype.card (K × I) := by
    rw [Fintype.card_prod]
    exact dvd_mul_of_dvd_right hw _
  -- Count every vertex once, with the diagonal included in the row.
  have count (x : K × I) :
      hits (rest c R x) + hits (R x.2) + (d-1) = Fintype.card (K × I) := by
    rw [← copy_hits x.1 x.2,← size (c x),
      ← hits.all (fun _ : K × I => True) (fun _ => trivial)]
    unfold hits
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : c x = c y
    · simp [rest,h]
      exact dis x y h
    by_cases e : copies K R x y <;> simp [rest,h,e]
  refine ⟨fun _ _ h he => h.1 (congrArg c he),
    fun _ _ h => ⟨h.1.symm,fun k => h.2 ⟨k.1.symm,hr.sym _ _ k.2⟩⟩,?_,?_⟩
  · intro x
    have hh : d-1 ∣ Fintype.card (K × I) := (dvd_mul_left _ _).trans mass
    rw [← count x,Nat.dvd_add_left (dvd_refl _),Nat.dvd_add_left (hr.deg _)] at hh
    exact hh
  · have hr' : d*(d-1) ∣ ∑ x : K × I, hits (R x.2) := by
      rw [Fintype.sum_prod_type]
      simpa using dvd_mul_of_dvd_right hr.total (Fintype.card K)
    have h := sum_congr (show (univ : Finset (K × I)) = univ from rfl)
      (fun x _ => count x)
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
      smul_eq_mul,smul_eq_mul] at h
    have hh := dvd_mul_of_dvd_left mass (Fintype.card (K × I))
    rw [← h,Nat.dvd_add_left (dvd_mul_of_dvd_left mass _),Nat.dvd_add_left hr'] at hh
    exact hh

end Rim

theorem rim {I : Type} [Fintype I] {d : ℕ} (hd : 3 ≤ d) (hp : 0 < Fintype.card I)
    (hw : d*(d-1) ∣ Fintype.card I) {R : I → I → Prop} (hr : Admissible d R)
    (M z : ℕ) (hm : 0 < M) (hz : Fintype.card I ∣ z) :
    ∃ (K : Type) (_ : Fintype K) (X F : K × I → K × I → Prop),
      Fintype.card (K × I) ≡ z [MOD M] ∧ Admissible d X ∧ Has d (cap Unit F) ∧
      (∀ x y, (X x y ∨ F x y) ↔ x ≠ y ∧ ¬copies K R x y) ∧
      (∀ x y, X x y → F x y → False) := by
  obtain ⟨q,rfl⟩ := hz
  let k := M * Fintype.card I + q
  have hk : d ≤ k := calc
    d ≤ d*(d-1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ Fintype.card I := Nat.le_of_dvd hp hw
    _ ≤ M * Fintype.card I := Nat.le_mul_of_pos_left _ hm
    _ ≤ k := Nat.le_add_right _ _
  haveI : NeZero k := ⟨by omega⟩
  let K := ZMod k
  obtain ⟨j⟩ : Nonempty (Fin (d-1) ↪ K) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,ZMod.card]; omega)
  have dw : d-1 ∣ Fintype.card I := (dvd_mul_left _ _).trans hw
  let A := Fin (Fintype.card I / (d-1))
  let e : I ≃ A × Fin (d-1) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.div_mul_cancel dw])
  let c := Rim.key e j
  have dis (x y) (h : c x = c y) (r : copies K R x y) : False :=
    hr.sep _ _ r.2 (congrArg Prod.snd (Rim.separate e j h r.1))
  refine ⟨K,inferInstance,Rim.rest c R,(fun x y => x ≠ y ∧ c x = c y),?_,
    Rim.admissible c hw hr (Rim.length e j) dis,Rim.star hd c (Rim.length e j),?_,
    fun _ _ h f => h.1 f.2⟩
  · rw [Fintype.card_prod,ZMod.card,Nat.mul_comm]
    exact (show k ≡ q [MOD M] from Nat.ModEq.self_mul_add).mul_left _
  · intro x y
    constructor
    · rintro (h|h)
      · exact ⟨fun he => h.1 (congrArg c he),h.2⟩
      · exact ⟨h.1,dis x y h.2⟩
    rintro ⟨n,h⟩
    by_cases he : c x = c y
    · exact .inr ⟨n,he⟩
    · exact .inl ⟨he,h⟩

end TorsionRealization.Design.Residue
