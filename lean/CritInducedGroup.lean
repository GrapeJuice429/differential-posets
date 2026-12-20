import CritFiniteFactors

/-!
# The cyclic factors of the induced critical group

Let the upper and lower ranks have sizes `n` and `m`, with `m` units
in the upper Smith chain and `u` units in the lower. Then the upper
critical group has `n + u - 2*m` factors of order `d`, followed by the
finite nonunit factors of the lower matrix multiplied by `d`.
-/

noncomputable section
namespace Critical
open Module Finset

variable {n m d : ℕ} {s : Fin n → ℕ} {t : Fin m → ℕ}

/-- The right side of (4). Addition before subtraction avoids truncating
a possibly negative intermediate integer. -/
abbrev inducedGroup (n d : ℕ) {m : ℕ} (t : Fin m → ℕ) :=
  (Fin (n + unitCount t - 2*m) → ZMod d) ×
    Invariants (fun i => d * finiteFactors t i)

theorem inducedGroup_finite (hd : 0 < d) (ht : DivChain t) (h : OneFree t) (n : ℕ) :
    Finite (inducedGroup n d t) := by
  letI : NeZero d := ⟨hd.ne'⟩
  letI : ∀ i, NeZero (d * finiteFactors t i) :=
    fun i => ⟨(Nat.mul_pos hd (lt_trans Nat.zero_lt_one (h.factors_gt_one ht i))).ne'⟩
  infer_instance

theorem units_divided (d : ℕ) (s : Fin n → ℕ) : unitCount s ≤ unitCount (divided d s) := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,by rw [divided,if_pos (mem_filter.mp hi).2]⟩

/-- Size inequality and the precise location of the end of the
nontrivial lower tail in the upper Smith chain. -/
theorem induced_lengths (hs : DivChain s) (ht : DivChain t)
    (h : ∀ i, s i ≠ 1 → d ∣ s i) (e : Invariants (divided d s) ≃ₗ[ℤ] Invariants t)
    (hu : unitCount s = m) :
    2*m ≤ n + unitCount t ∧ unitCount (divided d s) = m + (n + unitCount t - 2*m) := by
  have he := nonunits_equiv (hs.divided h) ht e
  have hl := units_divided d s
  have h₁ := unitCount_le t
  have h₂ := unitCount_le (divided d s)
  omega

theorem induced_invariants (hs : DivChain s) (ht : DivChain t) (hz : OneFree t)
    (h : ∀ i, s i ≠ 1 → d ∣ s i) (e : Invariants (divided d s) ≃ₗ[ℤ] Invariants t)
    (hu : unitCount s = m) : Nonempty (Invariants s ≃ₗ[ℤ] ℤ × inducedGroup n d t) := by
  let a := n + unitCount t - 2*m
  let b := m - unitCount t - 1
  have hlt := hz.unit_lt ht
  obtain ⟨hle,hdiv⟩ := induced_lengths hs ht h e hu
  change unitCount (divided d s) = m+a at hdiv
  have hn : n = m + (a + (b+1)) := by unfold a b; omega
  let U := fun i : Fin (a+(b+1)) => s ⟨m+i.val,by omega⟩
  let V := fun i : Fin (b+1) => s ⟨m+a+i.val,by omega⟩
  have hU : ∀ i : Fin (a+(b+1)), ∀ j : Fin a, i.val = j.val → U i = d := by
    intro i j hij
    let k : Fin n := ⟨m+i.val,by omega⟩
    have hk : k.val = m+i.val := rfl
    have hk' : s k ≠ 1 := (hs.unit_iff k).not.mpr (by omega)
    have hd : divided d s k = 1 := ((hs.divided h).unit_iff k).mpr (by omega)
    change s k = _
    rw [divided_eq h k hk',hd,mul_one]
  have hV : ∀ i : Fin (b+1), V i = d * t ⟨unitCount t + i.val,by unfold b at i; omega⟩ := by
    intro i
    let k : Fin n := ⟨m+a+i.val,by omega⟩
    let j : Fin m := ⟨unitCount t + i.val,by unfold b at i; omega⟩
    have hk : k.val = m+a+i.val := rfl
    have hj : j.val = unitCount t + i.val := rfl
    have hk' : s k ≠ 1 := (hs.unit_iff k).not.mpr (by omega)
    have he : n-k.val = m-j.val := by unfold b at hn; omega
    change s k = d * t j
    rw [divided_eq h k hk',(hs.divided h).entries_eq ht e k j he]
  obtain ⟨e₁⟩ := invariants_split s (fun _ : Fin m => 1) U hn
    (fun i j hij => (hs.unit_iff i).mpr (by omega))
    (fun i j hij => congrArg s (Fin.ext hij))
  obtain ⟨e₂⟩ := invariants_split U (fun _ : Fin a => d) V rfl hU
    (fun i j hij => congrArg s (Fin.ext (by simp only; omega)))
  obtain ⟨e₃⟩ := invariants_split V (fun i => d * finiteFactors t i) (fun _ : Fin 1 => 0) rfl
    (fun i j hij => by rw [hV]; exact congrArg (fun x => d * t x) (Fin.ext (by simp only; omega)))
    (fun i j hij => by
      rw [hV,(hz.2 _).mpr (by simp only; unfold b at hij; omega),mul_zero])
  let e₄ : Invariants (fun _ : Fin 1 => 0) ≃ₗ[ℤ] ℤ := LinearEquiv.piUnique ℤ (fun _ => ZMod 0)
  let e₅ := e₃.trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _) e₄)
  exact ⟨e₁.trans (LinearEquiv.uniqueProd.trans
    (e₂.trans ((LinearEquiv.prodCongr (LinearEquiv.refl _ _) e₅).trans
      ((LinearEquiv.prodAssoc _ _ _ _).symm.trans (LinearEquiv.prodComm _ _ _)))))⟩

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {X : A →ₗ[ℤ] B} {Y : B →ₗ[ℤ] A}

/-- The first formula in (4) for arbitrary split rectangular maps. -/
theorem induced_product [Module.Free ℤ B] [Module.Finite ℤ B]
    (hx : ∃ L : B →ₗ[ℤ] A, L.comp X = LinearMap.id) (hy : Function.Surjective Y)
    (hd : 0 < d) (hs : Smith (productMap X Y d) s) (ht : Smith (productMap Y X d) t)
    (hu : unitCount s = m) (hz : OneFree t) :
    2*m ≤ n + unitCount t ∧
      Nonempty (Submodule.torsion ℤ (Coker (productMap X Y d)) ≃ₗ[ℤ] inducedGroup n d t) := by
  obtain ⟨h,⟨e⟩⟩ := product_divided hx hy hd hs ht hu
  letI := inducedGroup_finite hd ht.chain hz n
  exact ⟨(induced_lengths hs.chain ht.chain h e hu).1,
    torsion_of_split (hs.cokernel.some.trans (induced_invariants hs.chain ht.chain hz h e hu).some)⟩

end Critical
