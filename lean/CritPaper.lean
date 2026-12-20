import CritMain
import TowerFixedWreath
import TowerSegmentCriteria
import TowerWordAction
import TowerWeightedSmith

/-! # Explicit forms of the main identities

Products in (1) are indexed by j, as printed,
including division by the common factor in both first entries. -/
namespace Critical.Paper
open Critical Critical.Virtual Polynomial Finset
open scoped Classical
noncomputable section

def paperP (p : ℕ → ℕ) (r n a : ℕ) : ℤ[X] :=
  ∏ j ∈ (range (n+1)).filter (fun j => a ≤ gap p (n-j)), (X - C ((r:ℤ) * j))

theorem reflect (p : ℕ → ℕ) (r n a : ℕ) :
    paperP p r n (a+1) = levelPoly p r n a := by
  unfold paperP levelPoly
  apply Finset.prod_bij (fun j _ => n-j)
  · intro j hj
    rw [mem_filter, mem_range] at hj
    rw [mem_levels]
    omega
  · intro j hj k hk eq
    rw [mem_filter, mem_range] at hj hk
    omega
  · intro i hi
    rw [mem_levels] at hi
    refine ⟨n-i,?_,by omega⟩
    rw [mem_filter, mem_range]
    rw [Nat.sub_sub_self hi.1]
    omega
  · intro j hj
    rw [mem_filter, mem_range] at hj
    rw [rootAt,Nat.sub_sub_self (by omega : j ≤ n)]

theorem eq1 (H : Type) [Group H] [Fintype H] {n : ℕ} (w : WordSum n) :
    let p := Young.ranks (Nat.card (ConjClasses H))
    let r := Fintype.card H
    let A : ℤ := (r:ℤ)*n
    let h := w.poly r - C ((w.poly r).eval A)
    Nonempty (K (Standard.V H w) ≃ₗ[ℤ]
      (Block (paperP p r n 1 /ₘ (X-C A)) (h /ₘ (X-C A)) ×
        (∀ i : Fin (maxGap p n - 1), Block (paperP p r n (i.val+2)) h))) := by
  intro p r A h
  have hp : p 0 = 1 := Young.ranks_zero _
  have eq (i : ℕ) : paperP p r n (i+2) = levelPoly p r n (i+1) := reflect p r n (i+1)
  have first : paperP p r n 1 /ₘ (X - C A) = shortPoly p r n := by
    rw [show paperP p r n 1 = levelPoly p r n 0 from reflect p r n 0,shortPoly_eq_div hp]
  have block_eq {P Q : ℤ[X]} (e : Q = P) : Block P h ≃ₗ[ℤ] Block Q h := by
    subst Q
    exact LinearEquiv.refl _ _
  have head {P Q : ℤ[X]} (e : Q = P) : Block P (h /ₘ (X-C A)) ≃ₗ[ℤ]
      Block Q (h /ₘ (X-C A)) := by
    subst Q
    exact LinearEquiv.refl _ _
  exact ⟨(Standard.critical_group H w).some.trans
    ((head first).prodCongr (LinearEquiv.piCongrRight fun i => block_eq (eq i.val)))⟩

theorem boundary_direct {n : ℕ} (hn : 2 ≤ n) (w : Walk n n) (hk : w.downs = n) :
    ∃ (b : ℕ) (s : Fin b → ℕ) (hb : 0 < b),
      Smith (laplacian (Standard.V Unit (WordSum.single w (by omega)))) s ∧
      s ⟨0,hb⟩ = Nat.gcd ((Ico 1 (n-1)).gcd (w.coefficients 1)) (w.coefficients 1 (n-1)+1) := by
  let T := Standard.tower Unit
  obtain ⟨s,hs⟩ := smith_exists (laplacian (Standard.V Unit (WordSum.single w (by omega))))
  have h := hs
  unfold Standard.V at h
  rw [DualTower.laplacian_eq,WordSum.single_poly] at h
  have hc := w.leading (by decide : 0 < 1)
  have he := w.expansion (by decide : 0 < 1)
  rw [hk] at hc he
  exact ⟨_,s,T.system.smith_size_pos T.rank_zero h,hs,
    T.system.boundary_first T.rank_zero (T.young_gaps rfl).one hn
      (w.monic 1) ((w.natDegree_poly 1).trans hk) hc he h⟩

theorem eq4 (H : Type) [Group H] [Fintype H] {n k : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (hd : 1 < inducedIndex (Fintype.card H) n k) :
    let r := Fintype.card H
    let d := inducedIndex r n k
    let p := Young.ranks (Nat.card (ConjClasses H))
    let X := (Standard.tower H).system.upPower n k
    ∃ (b : ℕ) (s : Fin b → ℕ),
      Smith ((d : ℤ) • LinearMap.id - (LinearMap.toMatrix' X).transpose.mulVecLin.comp X) s ∧
      b = p (n-k) ∧ OneFree s ∧
      unitCount s + (if r = 1 ∧ n = 2*k ∧ (Odd k ∨ k = 2) then 1 else 0) =
        (if 2*k ≤ n then p (n-2*k) else 0) ∧
      2*b ≤ p n + unitCount s ∧
      Nonempty (K (Standard.V H (fallingSum hk hn)) ≃ₗ[ℤ]
        (Fin (p n + unitCount s - 2*b) → ZMod d) ×
          (∀ i : Fin (b-unitCount s-1), ZMod (d * finiteFactors s i))) := by
  intro r d p X
  obtain ⟨s,hs⟩ := smith_exists ((Standard.tower H).system.lowerMatrix n k)
  obtain ⟨hb,hz,hu,hle,he⟩ := Standard.induced_permutation H hk hn hd hs
  refine ⟨_,s,?_,hb,hz,?_,hle,he⟩
  · rw [(Standard.tower H).lower_transpose_matrix] at hs
    exact hs
  change unitCount s + epsilon r n k = below p n (2*k)
  rw [hu]
  apply Nat.sub_add_cancel
  unfold epsilon
  split
  · rename_i cond
    rw [below,if_pos cond.2.1.ge,cond.2.1,Nat.sub_self]
    exact (Young.ranks_zero _).ge
  exact Nat.zero_le _

theorem weighted {c : ℕ} (hc : 0 < c) (d e : Fin c → ℕ)
    (hd : ∀ i, 0 < d i)
    (hr : ∑ i, (d i)^2 = ∑ i, (e i)^2) (hb : univ.gcd d = univ.gcd e)
    (Q : ℤ[X]) (n : ℕ) :
    ∃ (b : ℕ) (s : Fin b → ℕ), Smith (aeval (Young.W d n) Q) s ∧
      Smith (aeval (Young.W e n) Q) s := by
  obtain ⟨s,hs⟩ := smith_exists (aeval (Young.W d n) Q)
  obtain ⟨t,ht⟩ := smith_exists (aeval (Young.W e n) Q)
  have h := Young.weighted_smith (d := d) (e := e) hc hd hr hb n Q hs ht
  exact ⟨_,s,hs,h.symm ▸ ht⟩

/-- The argument of §9. Use the projection formula, minimal supports,
block averaging, transport and descending compatible coordinates. -/
theorem tower {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (i : ∀ n, G n →* G (n+1)) {r : ℕ} (hr : 0 < r)
    (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (base : (res (i 0)).comp (ind (i 0)) = (r:ℤ) • LinearMap.id)
    (step : ∀ n, (res (i (n+1))).comp (ind (i (n+1))) - (ind (i n)).comp (res (i n)) =
      (r:ℤ) • LinearMap.id) :
    Fintype.card (G 1) = r ∧ ∃ e : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, e (n+1) (i n x) = Gaetz.stdIncl (G 1) n (e n x) := by
  have t : DualTower i r := ⟨h0,hi,hr,base,fun n => sub_eq_iff_eq_add'.mp (step n)⟩
  have ht := ringDual_iff.mp t.relation
  exact Descent.from_cofinal_characters h0 hi ht hr (Gaetz.eventually_fixed_wreath h0 hi ht)

section Nullity
variable {n ℓ : ℕ} [Fact ℓ.Prime] (H : Type) [Group H] [Fintype H] (w : WordSum n)

/-- Proposition 3, with subtraction avoided even when the group is trivial. -/
theorem exact_nullity :
    modDim (K (Standard.V H w)) ℓ + 1 =
    residueSum (Young.ranks (Nat.card (ConjClasses H))) (Fintype.card H)
      n (centered (Fintype.card H) n (w.poly (Fintype.card H))) ℓ := by
  let T := Standard.tower H
  letI : Finite (K (Standard.V H w)) := T.critical_finite w
  letI : Module.Finite ℤ (K (Standard.V H w)) := Module.Finite.of_finite
  rw [← Standard.ranks_eq H]
  have h := T.system.critical_nullity T.rank_zero n (w.poly (Fintype.card H)) (ℓ := ℓ)
  rw [← T.laplacian_eq w, modDim_equiv (Standard.full_cokernel H w).some ℓ,
    modDim_prod (Fact.out : ℓ.Prime),modDim_int (Fact.out : ℓ.Prime),Nat.add_comm] at h
  exact h

/-- Infinite root multiplicity in the paper retains all gap terms. -/
theorem zero_reduction
    (hz : reducePoly ℓ (centered (Fintype.card H) n (w.poly (Fintype.card H))) = 0) :
    modDim (K (Standard.V H w)) ℓ + 1 =
    Young.ranks (Nat.card (ConjClasses H)) n := by
  let T := Standard.tower H
  rw [exact_nullity, ← Standard.ranks_eq H,
    residueSum_congr _ _ _ (Q := 0) (hz.trans (map_zero (reducePoly ℓ)).symm),
    ← T.system.mod_nullity T.rank_zero]
  have he : LinearMap.range (aeval (T.system.W n) (0 : ℤ[X])) = ⊥ := by
    rw [map_zero,LinearMap.range_zero]
  rw [modDim_equiv (Submodule.quotEquivOfEqBot _ he) ℓ, modDim_free (Fact.out : ℓ.Prime)]
  rfl

end Nullity
end
end Critical.Paper
