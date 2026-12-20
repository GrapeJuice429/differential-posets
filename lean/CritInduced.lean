import CritPowerUnits

/-!
# The induced permutation formula

The lower Smith chain can be any Smith presentation of the true lower
matrix. Its existence and uniqueness, including the singular entry, are
proved independently. In particular neither of the unit counts is an
assumption of the result.
-/

noncomputable section
namespace Critical
open Module

variable {r n k b : ℕ}

theorem below_twice (p : ℕ → ℕ) (h : k ≤ n) : below p (n-k) k = below p n (2*k) := by
  unfold below
  simp only [show n-k-k = n-2*k by omega,show (k ≤ n-k) = (2*k ≤ n) by ext; omega]

namespace System

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] (S : System M r)

/-- `X=U^k` from rank `n-k` to rank `n`. -/
abbrev upPower (n k : ℕ) := S.raise (Nat.sub_le n k)

/-- `Y=D^k` from rank `n` to rank `n-k`. -/
abbrev downPower (n k : ℕ) := S.lower (Nat.sub_le n k)

/-- The full matrix `dI-XY`. -/
abbrev upper (n k : ℕ) := productMap (S.upPower n k) (S.downPower n k) (inducedIndex r n k)

/-- The lower matrix `dI-YX`. -/
abbrev lowerMatrix (n k : ℕ) := productMap (S.downPower n k) (S.upPower n k) (inducedIndex r n k)

theorem upper_eq (hn : k ≤ n) : S.upper n k = criticalMatrix (S.W n) r n (falling r k) := by
  have h := S.falling_matrix (Nat.sub_le n k)
  rw [Nat.sub_sub_self hn] at h
  exact h.symm

theorem lowerMatrix_eq (hn : k ≤ n) :
    S.lowerMatrix n k = criticalMatrix (S.W (n-k)) r (n-k) (rising r k) := by
  have h := S.rising_matrix (Nat.sub_le n k)
  rw [Nat.sub_sub_self hn] at h
  exact h.symm

variable [∀ n, Module.Free ℤ (M n)] [∀ n, Module.Finite ℤ (M n)]

theorem upper_units (h₀ : ranks M 0 = 1) (hr : 0 < r) (hg : r = 1 → YoungGaps (ranks M))
    (hk : 0 < k) (hn : k ≤ n) (hd : 1 < inducedIndex r n k)
    {s : Fin b → ℕ} (hs : Smith (S.upper n k) s) :
    unitCount s = ranks M (n-k) := by
  rw [S.upper_eq hn] at hs
  exact S.falling_units h₀ hr hg hk hn hd hs

theorem lower_units (h₀ : ranks M 0 = 1) (hr : 0 < r) (hg : r = 1 → YoungGaps (ranks M))
    (hk : 0 < k) (hn : k ≤ n) {t : Fin b → ℕ} (ht : Smith (S.lowerMatrix n k) t) :
    OneFree t ∧ unitCount t = below (ranks M) n (2*k) - epsilon r n k := by
  rw [S.lowerMatrix_eq hn] at ht
  have he := S.rising_units h₀ hr hg hk ht
  rw [Nat.sub_add_cancel hn,below_twice _ hn] at he
  exact ⟨S.critical_one_free h₀ (rising_strict hr hk _) ht,he⟩

/-- Formula (4), with the finite factors and their number specified by the
lower Smith chain. Both cyclic groups and their direct product are actual
integer modules. -/
theorem induced_permutation (h₀ : ranks M 0 = 1) (hr : 0 < r)
    (hg : r = 1 → YoungGaps (ranks M)) (hk : 0 < k) (hn : k ≤ n)
    (hd : 1 < inducedIndex r n k) {t : Fin (ranks M (n-k)) → ℕ}
    (ht : Smith (S.lowerMatrix n k) t) :
    OneFree t ∧ unitCount t = below (ranks M) n (2*k) - epsilon r n k ∧
      2 * ranks M (n-k) ≤ ranks M n + unitCount t ∧
      Nonempty (Submodule.torsion ℤ (Coker (S.upper n k)) ≃ₗ[ℤ]
        inducedGroup (ranks M n) (inducedIndex r n k) t) := by
  obtain ⟨s,hs⟩ := smith_exists (S.upper n k)
  have hu := S.upper_units h₀ hr hg hk hn hd hs
  obtain ⟨hz,he⟩ := S.lower_units h₀ hr hg hk hn ht
  exact ⟨hz,he,induced_product (S.raise_split (Nat.sub_le n k))
    (S.lower_surjective (Nat.sub_le n k)) (lt_trans Nat.zero_lt_one hd) hs ht hu hz⟩

theorem induced_group (h₀ : ranks M 0 = 1) (hr : 0 < r)
    (hg : r = 1 → YoungGaps (ranks M)) (hk : 0 < k) (hn : k ≤ n)
    (hd : 1 < inducedIndex r n k) {t : Fin (ranks M (n-k)) → ℕ}
    (ht : Smith (S.lowerMatrix n k) t)
    (dim : M n →ₗ[ℤ] ℤ) (hdim : dim ≠ 0)
    (hw : ∀ x, dim (S.W n x) = (r : ℤ) * n * dim x) :
    Nonempty (criticalGroup (S.upper n k) dim ≃ₗ[ℤ]
      inducedGroup (ranks M n) (inducedIndex r n k) t) := by
  have he := (S.induced_permutation h₀ hr hg hk hn hd ht).2.2.2
  rw [S.upper_eq hn] at he ⊢
  let h := falling_strict hr hk hn
  exact ⟨(S.critical_dimension h₀ h dim hdim hw).some.trans
    ((S.critical h₀ h).some.symm.trans he.some)⟩

end System
end Critical
