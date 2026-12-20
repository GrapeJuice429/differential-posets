import TowerFixedBlock

/-!
# The supported subgroups in the actual tower

At any rank with minimal-support components of size r, each subgroup fixing
the complement of a component is a conjugate of the copy of G₁. Its action
is regular, and the setwise stabilizer has exactly the same action there.
-/

namespace Critical.Gaetz

section
variable {H K X : Type} [Group H] [Group K] [MulAction K X]

def conjugatedEmbedding (f : H →* K) (t : K) : H →* K :=
  (MulAut.conj t).toMonoidHom.comp f

theorem conjugatedEmbedding_apply (f : H →* K) (t : K) (a : H) :
    conjugatedEmbedding f t a = t * f a * t⁻¹ := rfl

theorem conjugated_no_fusion (f : H →* K) (t : K)
    (hnf : ∀ a b, IsConj (f a) (f b) → IsConj a b)
    (a b : H) (he : IsConj (conjugatedEmbedding f t a) (conjugatedEmbedding f t b)) :
    IsConj a b := by
  have hc (u : H) : IsConj (f u) (conjugatedEmbedding f t u) := isConj_iff.mpr ⟨t,rfl⟩
  exact hnf a b ((hc a).trans (he.trans (hc b).symm))

theorem RegularBlock.transport [Fintype H] {B D : Set X} {f : H →* K}
    (h : RegularBlock f B) {t : K} (ht : ∀ x, t • x ∈ D ↔ x ∈ B) :
    RegularBlock (conjugatedEmbedding f t) D := by
  constructor
  · refine Eq.trans ?_ h.card
    exact (Nat.card_congr (Equiv.subtypeEquiv (MulAction.toPerm t) fun x => (ht x).symm)).symm
  · intro a ha y
    obtain ⟨x,rfl⟩ := (MulAction.toPerm t).surjective y
    rw [MulAction.toPerm_apply,conjugatedEmbedding_apply,mul_smul,mul_smul,inv_smul_smul,
      (MulAction.injective t).ne_iff,h.support a ha,ht]

end

section
variable {A K : Type} [Group A] [Group K] {j : A →* K} {r : ℕ}

/-- Transport of points between any two support components. -/
theorem transport_components (c d : (suppGraph j r).ConnectedComponent) :
    ∃ t : K, ∀ x, t • x ∈ d.supp ↔ x ∈ c.supp := by
  obtain ⟨x,hx⟩ := c.nonempty_supp
  obtain ⟨y,hy⟩ := d.nonempty_supp
  obtain ⟨t,ht⟩ := MulAction.exists_smul_eq K x y
  have e : onBlocks j r t c = d := by
    rw [← (c.mem_supp_iff x).mp hx]
    change (suppGraph j r).connectedComponentMk (t • x) = d
    rw [ht]
    exact hy
  refine ⟨t,fun z => ?_⟩
  rw [d.mem_supp_iff,c.mem_supp_iff,← e]
  change onBlocks j r t ((suppGraph j r).connectedComponentMk z) = onBlocks j r t c ↔ _
  exact (onBlocks j r t).injective.eq_iff

end

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

/-- The regular group and the stabilizer assertion on *each* support component.
The group is exhibited by a conjugate of the actual composite inclusion. -/
theorem tower_regular_block (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 2 ≤ r) {n : ℕ}
    (hb : ∀ c : (suppGraph (i n) r).ConnectedComponent, Nat.card c.supp = r)
    (c : (suppGraph (i n) r).ConnectedComponent) :
    ∃ t : G (n+1),
      let f := conjugatedEmbedding (embed i (Nat.succ_le_succ (Nat.zero_le n))) t
      RegularBlock f c.supp ∧ f.range = fixingSubgroup (G (n+1)) c.suppᶜ ∧
      ∀ g : G (n+1), (∀ x, g • x ∈ c.supp ↔ x ∈ c.supp) →
        ∃ a : G 1, ∀ x ∈ c.supp, g • x = f a • x := by
  have hc : Fintype.card (G 1) = r := by simpa using tower_order h0 hi ht 1
  have hs : 2 ≤ Fintype.card (G 1) := hc.symm ▸ hr
  have hp : 0 < r := by omega
  obtain ⟨d,hd⟩ := first_block h0 hi ht hr hb
  let j := embed i (Nat.succ_le_succ (Nat.zero_le n))
  have home : RegularBlock j d.supp := ⟨(hb d).trans hc.symm,hd⟩
  obtain ⟨t,htd⟩ := transport_components d c
  have reg := home.transport htd
  have hmod (g k : G (n+1)) : fixed (i n) g ≡ fixed (i n) k [MOD Fintype.card (G 1)] := by
    rw [hc]
    exact (Nat.modEq_zero_iff_dvd.mpr (dual_fixed_dvd ht hp n g)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dual_fixed_dvd ht hp n k)).symm
  have full := reg.full_supported (coset_faithful h0 hi ht n) hmod
  have hnf (a b : G 1) : IsConj (j a) (j b) → IsConj a b :=
    (dual_no_fusion ht hp (Nat.succ_le_succ (Nat.zero_le n)) a b).mp
  exact ⟨t,reg,full,fun _ => reg.stabilizer_acts hs full (conjugated_no_fusion j t hnf) hmod⟩

end Critical.Gaetz
