import MarkedInput

/-!
# Prescriptions with a given auxiliary group

In §5 the prescribed labels in `H × E` are of the form `(h, 0)`. A single
lift on `H` suffices. Each required vector has entries zero or one, so its
residue determines the vector. Negation preserves its support. Thus two
such residues can be opposite only if they coincide, in which case the
same lift serves both signs.
-/

namespace TorsionRealization
noncomputable section

namespace MarkedAuxiliary
open scoped Classical

variable {ι H : Type} [AddCommGroup H] {d : ι → ℕ}
  (e : H ≃+ ((i : ι) → ZMod (d i)))

theorem shape_coords [DecidableEq ι] {w : ι → ℤ} (hw : SpecialShape w) (i : ι) :
    w i = 0 ∨ w i = 1 := by
  rcases hw with ⟨k, rfl⟩ | ⟨k, l, hkl, rfl⟩
  · simp [Pi.single_apply]; exact em' _
  · by_cases h : i = k
    · subst i
      simp [hkl]
    · simp [Pi.single_apply, h]; exact em' _

def Binary (h : H) : Prop := ∀ i, (e h i).val ≤ 1

def lift (h : H) : ι → ℤ :=
  if Binary e h then fun i => (e h i).val
  else if Binary e (-h) then fun i => -((e (-h) i).val : ℤ)
  else fun i => (e h i).val

theorem lift_zero : lift e 0 = 0 := by
  funext i
  simp [lift, Binary]

theorem lift_residue (hd : ∀ i, 1 < d i) (h : H) (i : ι) :
    (lift e h i : ZMod (d i)) = e h i := by
  haveI : NeZero (d i) := ⟨by specialize hd i; omega⟩
  unfold lift
  split
  · simp
  · split <;> simp

theorem self_opposite (hd : ∀ i, 1 < d i) {h : H}
    (hp : Binary e h) (hn : Binary e (-h)) : -h = h := by
  apply e.injective
  funext i
  haveI : NeZero (d i) := ⟨by specialize hd i; omega⟩
  apply ZMod.val_injective
  have hz : (e (-h) i).val = 0 ↔ (e h i).val = 0 := by simp [ZMod.val_eq_zero]
  specialize hp i
  specialize hn i
  omega

theorem lift_neg (hd : ∀ i, 1 < d i) {h : H} (hp : Binary e h) :
    lift e (-h) = if -h = h then lift e h else -lift e h := by
  by_cases he : -h = h
  · rw [if_pos he, he]
  · have hn : ¬Binary e (-h) := fun hn => he (self_opposite e hd hp hn)
    funext i
    simp [lift, he, hp, hn]

theorem lift_shape [DecidableEq ι] (hd : ∀ i, 1 < d i) {w : ι → ℤ}
    (hw : SpecialShape w) {h : H} (hh : e h = fun i => (w i : ZMod (d i))) :
    Binary e h ∧ lift e h = w := by
  have coord (i : ι) : (e h i).val ≤ 1 ∧ ((e h i).val : ℤ) = w i := by
    simp only [hh]
    rcases shape_coords hw i with hi | hi
    · simp [hi]
    · rw [hi, Int.cast_one, ← Nat.cast_one (R := ZMod (d i)), ZMod.val_natCast_of_lt (hd i)]
      exact ⟨le_rfl, rfl⟩
  have hb : Binary e h := fun i => (coord i).1
  refine ⟨hb, ?_⟩
  rw [lift, if_pos hb]
  exact funext fun i => (coord i).2

theorem repeated {B E : Type} [Fintype B] [Fintype E] {N : ℕ}
    (mass : N^2 ∣ Fintype.card E) (f : B → ℤ) :
    (∑ x : B × E, f x.1) ≡ 0 [ZMOD (N : ℤ)^2] := by
  rw [Int.modEq_zero_iff_dvd, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Nat.cast_pow]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr mass) _

end MarkedAuxiliary

open MarkedAuxiliary

/-- The auxiliary group in §5.2 can be fixed in advance. The map is the
projection, requests have trivial auxiliary coordinate, and the integral
lift is constant on every fibre. -/
theorem prescribe_aux {ι H E : Type} [Fintype ι] [AddCommGroup H] [Fintype H]
    [AddCommGroup E] [Fintype E] (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (e : H ≃+ ((i : ι) → ZMod (d i))) (N : ℕ) (hN : 0 < N)
    (M : Matrix ι ι ℤ) (hs : M.IsSymm) (large : 3 ≤ Fintype.card (H × E))
    (total : (∑ a : H × E, a) = 0) (mass : N^2 ∣ Fintype.card E) :
    ∃ (S : Type) (_ : Fintype S) (P : Prescription H d e N M (H × E) S),
      P.map = AddMonoidHom.fst H E ∧ (∀ s, (P.req.label s).2 = 0) ∧
      (∀ h z, P.w (h,z) = P.w (h,0)) := by
  classical
  obtain ⟨S, _, v, c, hv, hc, hm⟩ :=
    outer_decomposition_shapes M hs N 11 hN (by decide)
  let h : S → H := fun s => e.symm fun i => (v s i : ZMod (d i))
  have hn (s : S) : h s ≠ 0 := by
    intro he
    apply (hv s).nonzero d hd
    simpa [h] using congrArg e he
  have selected (s : S) : Binary e (h s) ∧ lift e (h s) = v s :=
    lift_shape e hd (hv s) (e.apply_symm_apply _)
  let req : Requests (H × E) S :=
    { label := fun s => (h s, 0)
      nz := fun s he => hn s (congrArg Prod.fst he)
      exceptional := fun s => decide (c s = 11) }
  refine ⟨S, inferInstance, {
    map := AddMonoidHom.fst H E
    onto := fun x => ⟨(x, 0), rfl⟩
    large := large
    total := total
    req := req
    w := fun a => lift e a.1
    zero := lift_zero e
    lifts := fun a => lift_residue e hd a.1
    signs := ?_
    vanish := fun i j => repeated mass (fun x => lift e x i * lift e x j)
    residue := ?_ }, rfl, fun _ => rfl, fun _ _ => rfl⟩
  · intro s i j
    change lift e (-(h s)) i * lift e (-(h s)) j = lift e (h s) i * lift e (h s) j
    rw [lift_neg e hd (selected s).1]
    split
    · rfl
    · simp
  · intro i j
    apply Int.ModEq.trans _ (hm i j)
    apply congrArg (fun x : ℤ => x % ((N : ℤ)^2))
    apply Finset.sum_congr rfl
    intro s _
    rcases hc s with hcs | hcs <;> simp [req, hcs, (selected s).2]

end
end TorsionRealization
