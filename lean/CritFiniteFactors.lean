import CritDivide

/-!
# Removing the free factor from an integer Smith chain

A prime larger than the finite part and every positive entry detects
exactly the trailing zeros. In the case of free rank one, the finite
nonunit factors therefore occupy precisely the interval between the
unit prefix and the final zero.
-/

noncomputable section
namespace Critical
open Module Submodule Finset

variable {m n a b d : ℕ} {s : Fin n → ℕ} {t : Fin m → ℕ}
  {A G : Type} [AddCommGroup A] [AddCommGroup G]

theorem modDim_small [Finite G] {p : ℕ} (hp : p.Prime) (h : Nat.card G < p) :
    modDim G p = 0 := by
  letI : Module.Finite ℤ G := Module.Finite.of_finite
  have hh := Nat.card_le_card_of_surjective (reduction G p) (reduction_surjective G p)
  rw [mod_card G hp] at hh
  by_contra he
  exact h.not_ge ((le_self_pow₀ hp.one_lt.le he).trans hh)

/-- Precisely the last coordinate is zero. -/
def OneFree (s : Fin n → ℕ) : Prop :=
  0 < n ∧ ∀ i, s i = 0 ↔ i.val + 1 = n

theorem Smith.one_free {T : Module.End ℤ A} [Finite G] (hs : Smith T s)
    (he : Nonempty (Coker T ≃ₗ[ℤ] ℤ × G)) : OneFree s := by
  letI : Module.Finite ℤ G := Module.Finite.of_finite
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (Nat.card G + (∑ i, s i) + 1)
  have h : divisibleCount s p = 1 := by
    rw [← hs.nullity hprime,modDim_equiv he.some p,modDim_prod hprime,modDim_int hprime,
      modDim_small hprime (by omega),add_zero]
  have hn := divisibleCount_le s hprime
  refine ⟨by omega,fun i => ?_⟩
  have hi : s i ≤ ∑ j, s j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hd : p ∣ s i ↔ s i = 0 :=
    ⟨fun hd => by
      by_contra hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
      omega,fun he => by rw [he]; exact dvd_zero _⟩
  rw [← hd,hs.chain.dvd_iff,h]
  omega

theorem OneFree.unit_lt (h : OneFree s) (hs : DivChain s) : unitCount s < n := by
  let j : Fin n := ⟨n-1,by have := h.1; omega⟩
  have hj : j.val + 1 = n := by simp [j,Nat.sub_add_cancel h.1]
  have he := hs.unit_iff j
  rw [(h.2 j).mpr hj] at he
  omega

/-- The strictly nontrivial finite entries in increasing divisibility order. -/
def finiteFactors (s : Fin n → ℕ) (i : Fin (n - unitCount s - 1)) : ℕ :=
  s ⟨unitCount s + i.val,by omega⟩

theorem DivChain.finiteFactors (h : DivChain s) : DivChain (finiteFactors s) :=
  fun i j hij => h _ _ (by
    change unitCount s + i.val ≤ unitCount s + j.val
    exact Nat.add_le_add_left hij _)

theorem OneFree.factors_gt_one (h : OneFree s) (hs : DivChain s)
    (i : Fin (n - unitCount s - 1)) : 1 < finiteFactors s i := by
  let j : Fin n := ⟨unitCount s + i.val,by omega⟩
  have he := hs.unit_iff j
  have hz := h.2 j
  have hj : j.val = unitCount s + i.val := rfl
  change 1 < s j
  omega

def splitFin (E : Fin (a+b) → Type) [∀ i, AddCommGroup (E i)] :
    (∀ i, E i) ≃ₗ[ℤ] (∀ i : Fin a, E (i.castAdd b)) × (∀ j : Fin b, E (j.natAdd a)) where
  toFun x := (fun i => x (i.castAdd b),fun j => x (j.natAdd a))
  invFun x := Fin.addCases x.1 x.2
  left_inv x := by
    funext i
    cases i using Fin.addCases <;> simp
  right_inv x := by
    apply Prod.ext <;> funext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem invariants_split (s : Fin n → ℕ) (left : Fin a → ℕ) (right : Fin b → ℕ)
    (h : n = a+b)
    (hl : ∀ i j, i.val = j.val → s i = left j)
    (hr : ∀ i j, i.val = a+j.val → s i = right j) :
    Nonempty (Invariants s ≃ₗ[ℤ] Invariants left × Invariants right) := by
  subst n
  have he₁ : left = fun i : Fin a => s (i.castAdd b) := funext fun i => (hl _ i rfl).symm
  have he₂ : right = fun j : Fin b => s (j.natAdd a) := funext fun j => (hr _ j rfl).symm
  rw [he₁,he₂]
  exact ⟨splitFin (fun i => ZMod (s i))⟩

/-- Erase both the initial units and the final zero. -/
theorem OneFree.invariants (h : OneFree s) (hs : DivChain s) :
    Nonempty (Invariants s ≃ₗ[ℤ] ℤ × Invariants (finiteFactors s)) := by
  let k := n-unitCount s-1
  have hu := h.unit_lt hs
  have hn : n = unitCount s + (k+1) := by unfold k; omega
  let u := fun i : Fin (k+1) => s ⟨unitCount s + i.val,by omega⟩
  obtain ⟨e₁⟩ := invariants_split s (fun _ : Fin (unitCount s) => 1) u hn
    (fun i j hij => (hs.unit_iff i).mpr (by omega))
    (fun i j hij => congrArg s (Fin.ext hij))
  obtain ⟨e₂⟩ := invariants_split u (finiteFactors s) (fun _ : Fin 1 => 0) rfl
    (fun i j hij => congrArg s (Fin.ext (by simp only; omega)))
    (fun i j hij => (h.2 _).mpr (by simp only; omega))
  let e₃ : Invariants (fun _ : Fin 1 => 0) ≃ₗ[ℤ] ℤ := LinearEquiv.piUnique ℤ (fun _ => ZMod 0)
  exact ⟨e₁.trans (LinearEquiv.uniqueProd.trans
    (e₂.trans ((LinearEquiv.prodCongr (LinearEquiv.refl _ _) e₃).trans
      (LinearEquiv.prodComm _ _ _))))⟩

theorem OneFree.finite (h : OneFree s) (hs : DivChain s) :
    Finite (Invariants (finiteFactors s)) := by
  letI : ∀ i, NeZero (finiteFactors s i) := fun i =>
    ⟨(lt_trans Nat.zero_lt_one (h.factors_gt_one hs i)).ne'⟩
  infer_instance

theorem Smith.finite_factors {T : Module.End ℤ A} (hs : Smith T s) (h : OneFree s) :
    Nonempty (Submodule.torsion ℤ (Coker T) ≃ₗ[ℤ] Invariants (finiteFactors s)) := by
  letI := h.finite hs.chain
  exact torsion_of_split (hs.cokernel.some.trans (h.invariants hs.chain).some)

end Critical
