import MarkedForward

/- Obtain (8) without natural subtraction, a genuine free rank-one splitting, and
   the full elementary family with common forward Smith data at every rank. -/
namespace TorsionRealization.Direct
open TorsionRealization Matrix Function
noncomputable section

variable {r : ℕ} {a : ℕ → ℕ} {X : Type} [PartialOrder X]

abbrev Kmat (o : Differential.Ordinary r a X) :=
  ((3*r : ℕ) : ℤ) • (1 : Matrix (Fin (a 3)) (Fin (a 3)) ℤ) -
    incidenceZ o 2 * (incidenceZ o 2)ᵀ

abbrev dimension (p : ℕ) (G : Type) [AddCommGroup G] :=
  Module.finrank (ZMod p) (ModN G p)

theorem direct_critical (o : Differential.Ordinary r a X) (p : ℕ) [Fact p.Prime] (hp : p ∣ r) :
    Nonempty (((Fin (a 3) → ℤ) ⧸ LinearMap.range (Kmat o).mulVecLin) ≃+
      ((Fin 1 → ℤ) × torsion (Kmat o))) ∧
    dimension p (torsion (Kmat o)) + a 2 + 1 =
      a 3 + dimension p (torsion (incidenceZ o 2 * (incidenceZ o 2)ᵀ)) := by
  refine ⟨critical_free_part (ordinary_prefix o),?_⟩
  have h := critical_rank (ordinary_prefix o) p hp
  rw [Fintype.card_fin,Fintype.card_fin] at h
  change pRank p (TorCok (criticalMatrix r (upZ o 2))) = a 3 - a 2 - 1 +
    pRank p (TorCok (upZ o 2 * (upZ o 2)ᵀ)) at h
  have gap : a 2 + 1 ≤ a 3 := o.gap_floor 2
  change pRank p (TorCok (criticalMatrix r (upZ o 2))) + a 2 + 1 =
    a 3 + pRank p (TorCok (upZ o 2 * (upZ o 2)ᵀ))
  omega

theorem actual_family (p k : ℕ) [Fact p.Prime] :
    ∃ L : ℕ, 0 < L ∧ p ∣ L ∧ ∀ r : ℕ, 0 < r → L ∣ r →
    ∃ (a : ℕ → ℕ) (q : Fin (k+1) → ExampleOrder r a) (d : (n : ℕ) → Fin (a n) → ℕ),
      (∀ n i, 0 < d n i) ∧
      Injective (fun s => dimension p (torsion (Kmat (q s).o))) ∧
      ∀ s, (∀ n, forwardSmith (incidenceZ (q s).o n) (d n)) ∧
        Nonempty (torsion (incidenceZ (q s).o 2) ≃+ (Fin k → ZMod p)) ∧
        Nonempty (torsion (incidenceZ (q s).o 2 * (incidenceZ (q s).o 2)ᵀ) ≃+
          ((Fin s.val → ZMod (p^2)) × (Fin (2*k-2*s.val) → ZMod p))) ∧
        Module.finrank (ZMod p) (LinearMap.ker
          ((incidenceZ (q s).o 2).map (Int.castRingHom (ZMod p))).mulVecLin) = k ∧
        Module.finrank (ZMod p) (LinearMap.range (kernelDot p (incidenceZ (q s).o 2))) = s.val ∧
        dimension p (torsion (Kmat (q s).o)) + a 2 + 1 + s.val = a 3 + 2*k := by
  obtain ⟨L,hL,dv,F⟩ := elementary_family p k
  refine ⟨L,hL,dv,?_⟩
  intro r hr hd
  obtain ⟨a,q,d,inj,each⟩ := F r hr hd
  refine ⟨a,q,d,fun n => (smith_all _ (each 0).1 n).1,inj,?_⟩
  intro s
  obtain ⟨smith,_,up,gram,dim,dot,crit⟩ := each s
  refine ⟨fun n => (smith_all _ smith n).2,up,gram,dim,dot,?_⟩
  have gap : a 2 + 1 ≤ a 3 := (q s).o.gap_floor 2
  change (q s).critical p + a 2 + 1 + s.val = _
  omega

theorem zero_family :
    ∃ r a, 0 < r ∧ 2 ∣ r ∧ ∃ q : ExampleOrder r a,
      dimension 2 (torsion (Kmat q.o)) + a 2 + 1 = a 3 := by
  obtain ⟨L,hL,dv,h⟩ := actual_family 2 0
  obtain ⟨a,q,_,_,_,each⟩ := h L hL (dvd_refl _)
  refine ⟨L,a,hL,dv,q 0,?_⟩
  simpa using (each 0).2.2.2.2.2

theorem concrete_many :
    ∃ r a, 0 < r ∧ 3 ∣ r ∧ ∃ q : Fin 4 → ExampleOrder r a,
      Injective (fun s => dimension 3 (torsion (Kmat (q s).o))) := by
  obtain ⟨L,hL,dv,h⟩ := actual_family 3 3
  obtain ⟨a,q,_,_,inj,_⟩ := h L hL (dvd_refl _)
  exact ⟨L,a,hL,dv,q,inj⟩

end
end TorsionRealization.Direct
