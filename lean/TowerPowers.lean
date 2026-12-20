import TowerFalling

/-! # The rectangular maps for powers of induction and restriction -/

noncomputable section
namespace Critical
open Polynomial
variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] {r m n a : ℕ}

namespace System

variable (S : System M r)

/-- Apply all the down maps between the indicated ranks. -/
def lower (h : m ≤ n) : M n →ₗ[ℤ] M m :=
  Nat.leRecOn (C := fun k => M k →ₗ[ℤ] M m) h
    (fun {k} L => L.comp (S.D k)) LinearMap.id

@[simp] theorem lower_self (m : ℕ) : S.lower (le_refl m) = LinearMap.id :=
  Nat.leRecOn_self _

theorem lower_succ (h : m ≤ n) :
    S.lower (Nat.le_succ_of_le h) = (S.lower h).comp (S.D n) :=
  Nat.leRecOn_succ h _

theorem lower_surjective (h : m ≤ n) : Function.Surjective (S.lower h) := by
  induction n, h using Nat.le_induction with
  | base => rw [lower_self]; exact Function.surjective_id
  | succ n h ih =>
    rw [S.lower_succ h]
    exact ih.comp (S.onto _)

theorem raise_split (h : m ≤ n) :
    ∃ L : M n →ₗ[ℤ] M m, L.comp (S.raise h) = LinearMap.id := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨LinearMap.id,by rw [raise_self]; rfl⟩
  | succ n h ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨R,hR⟩ := S.split n
    refine ⟨L.comp R, ?_⟩
    rw [S.raise_succ h, LinearMap.comp_assoc, ← LinearMap.comp_assoc (S.raise h), hR,
      LinearMap.id_comp, hL]

end System

namespace Walk

def ascend (h : m ≤ n) : Walk a m → Walk a n :=
  Nat.leRecOn (C := fun k => Walk a m → Walk a k) h (fun f p => (f p).up) id

def descend (h : m ≤ n) : Walk a n → Walk a m :=
  Nat.leRecOn (C := fun k => Walk a k → Walk a m) h (fun f p => f p.down) id

theorem ascend_self (p : Walk a m) : ascend (le_refl m) p = p := by
  rw [ascend, Nat.leRecOn_self]; rfl

theorem descend_self (p : Walk a m) : descend (le_refl m) p = p := by
  rw [descend, Nat.leRecOn_self]; rfl

theorem ascend_succ (h : m ≤ n) (p : Walk a m) :
    ascend (Nat.le_succ_of_le h) p = (ascend h p).up := by
  rw [ascend,Nat.leRecOn_succ h]; rfl

theorem descend_succ (h : m ≤ n) (p : Walk a (n+1)) :
    descend (Nat.le_succ_of_le h) p = descend h p.down := by
  rw [descend,Nat.leRecOn_succ h]; rfl

theorem ascend_run (h : m ≤ n) (p : Walk a m) (S : System M r) :
    (ascend h p).run S = (S.raise h).comp (p.run S) := by
  induction n, h using Nat.le_induction with
  | base => rw [ascend_self, System.raise_self, LinearMap.id_comp]
  | succ n h ih =>
    rw [ascend_succ h, run, ih, S.raise_succ h, LinearMap.comp_assoc]

theorem descend_run (h : m ≤ n) (p : Walk a n) (S : System M r) :
    (descend h p).run S = (S.lower h).comp (p.run S) := by
  induction n, h using Nat.le_induction with
  | base => rw [descend_self, System.lower_self, LinearMap.id_comp]
  | succ n h ih =>
    rw [descend_succ h, ih, run, S.lower_succ h, LinearMap.comp_assoc]

theorem ascend_poly (h : m ≤ n) (p : Walk a m) (r : ℕ) :
    (ascend h p).poly r = p.poly r := by
  induction n, h using Nat.le_induction with
  | base => rw [ascend_self]
  | succ n h ih => rw [ascend_succ h, poly, ih]

theorem descend_poly (h : m ≤ n) (p : Walk a n) (r : ℕ) :
    (descend h p).poly r = p.poly r *
      ∏ i ∈ Finset.range (n-m), (X + C ((r : ℤ) * ((m : ℤ) + 1 + i - a))) := by
  induction n, h using Nat.le_induction with
  | base => simp [descend_self]
  | succ n h ih =>
    rw [descend_succ h, ih, poly, Nat.succ_sub h, Finset.prod_range_succ,
      Nat.cast_sub h, show (m : ℤ) + 1 + (n - m) - a = n + 1 - a by ring,
      mul_assoc, mul_comm (X + _)]

def fallingWord (h : m ≤ n) : Walk n n := ascend h (descend h done)

def risingWord (h : m ≤ n) : Walk m m := descend h (ascend h done)

theorem fallingWord_poly (h : m ≤ n) (r : ℕ) :
    (fallingWord h).poly r = falling r (n-m) := by
  rw [fallingWord, ascend_poly, descend_poly, poly, one_mul, falling,
    ← Finset.prod_range_reflect (fun j => X - C ((r : ℤ) * j)) (n-m)]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : (m : ℤ) + 1 + j - n = -((↑(n-m-1-j) : ℤ)) := by omega
  rw [he,mul_neg, _root_.map_neg, sub_eq_add_neg]

theorem risingWord_poly (h : m ≤ n) (r : ℕ) :
    (risingWord h).poly r = rising r (n-m) := by
  rw [risingWord, descend_poly, ascend_poly, poly, one_mul, rising]
  apply Finset.prod_congr rfl
  intro j _
  rw [show (m : ℤ) + 1 + j - m = j + 1 by ring]

theorem ascend_downs (h : m ≤ n) (p : Walk a m) : (ascend h p).downs = p.downs := by
  induction n, h using Nat.le_induction with
  | base => rw [ascend_self]
  | succ n h ih => rw [ascend_succ h, downs, ih]

theorem descend_downs (h : m ≤ n) (p : Walk a n) :
    (descend h p).downs = p.downs + (n-m) := by
  induction n, h using Nat.le_induction with
  | base => simp [descend_self]
  | succ n h ih => rw [descend_succ h, ih, downs]; omega

@[simp] theorem risingWord_downs (h : m ≤ n) : (risingWord h).downs = n - m := by
  simp [risingWord, ascend_downs, descend_downs, downs]

@[simp] theorem fallingWord_downs (h : m ≤ n) : (fallingWord h).downs = n - m := by
  simp [fallingWord, ascend_downs, descend_downs, downs]

end Walk

namespace System

variable (S : System M r)

theorem raise_lower (h : m ≤ n) :
    (S.raise h).comp (S.lower h) = aeval (S.W n) (falling r (n-m)) := by
  rw [← Walk.fallingWord_poly h, ← Walk.run_eq_aeval, Walk.fallingWord,
      Walk.ascend_run, Walk.descend_run, Walk.run, LinearMap.comp_id]

theorem lower_raise (h : m ≤ n) :
    (S.lower h).comp (S.raise h) = aeval (S.W m) (rising r (n-m)) := by
  rw [← Walk.risingWord_poly h, ← Walk.run_eq_aeval, Walk.risingWord,
      Walk.descend_run, Walk.ascend_run, Walk.run, LinearMap.comp_id]

end System
end Critical
