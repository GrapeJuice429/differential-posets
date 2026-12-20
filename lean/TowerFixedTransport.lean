import TowerFixedSupport

/-!
# Transporting a single regular block to wreath coordinates

Choose one transporter to each block. In those coordinates the action on
a source block is a left translation, because the transporter back from the
destination puts the action in the setwise stabilizer of the original block.
-/
namespace Critical.Gaetz

variable {H K X C : Type} [Group H] [Fintype H] [Group K] [MulAction K X] [Finite X]
    {B : Set X} {f : H →* K} {n : ℕ}

/-- A labelling of the points by pairs (block, group element) in which
every ambient group element acts by a wreath permutation. -/
theorem RegularBlock.coordinates (reg : RegularBlock f B)
    (hstab : ∀ g : K, (∀ x, g • x ∈ B ↔ x ∈ B) → ∃ a : H, ∀ x ∈ B, g • x = f a • x)
    (pr : X → C) (names : Fin n ≃ C) (π : K →* Equiv.Perm C)
    (he : ∀ g : K, ∀ x, pr (g • x) = π g (pr x))
    (ht : ∀ c : C, ∃ t : K, ∀ x, pr (t • x) = c ↔ x ∈ B) :
    ∃ E : Fin n × H ≃ X, (∀ j a, pr (E (j,a)) = names j) ∧
      ∀ g : K, ∃ w : Wreath H n, ∀ p, g • E p = E (coordinatePerm w p) := by
  classical
  obtain ⟨⟨x₀,hx₀⟩⟩ := (Nat.card_pos_iff.mp (reg.card.symm ▸ Fintype.card_pos : 0 < Nat.card B)).1
  choose t ht using fun j => ht (names j)
  have hinv (j) (x : X) : (t j)⁻¹ • x ∈ B ↔ pr x = names j := by
    rw [← ht j,smul_inv_smul]
  let F (p : Fin n × H) := t p.1 • f p.2 • x₀
  have hf (j a) : pr (F (j,a)) = names j := (ht j _).mpr (reg.maps a hx₀)
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨j,a⟩ ⟨k,b⟩ h
      obtain rfl : j = k := names.injective ((hf j a).symm.trans ((congrArg pr h).trans (hf k b)))
      have h' : f a • x₀ = f b • x₀ := MulAction.injective (t j) h
      exact Prod.ext rfl ((reg.regular hx₀ (reg.maps b hx₀)).unique h' rfl)
    · intro x
      let j := names.symm (pr x)
      have hx := (hinv j x).mpr (names.apply_symm_apply _).symm
      obtain ⟨a,ha,_⟩ := reg.regular hx₀ hx
      exact ⟨(j,a),by simp only [F,ha,smul_inv_smul]⟩
  refine ⟨Equiv.ofBijective F bij,hf,fun g => ?_⟩
  let p : Equiv.Perm (Fin n) := names.trans ((π g).trans names.symm)
  have hp (j) : names (p j) = π g (names j) := names.apply_symm_apply _
  let s (j) := (t (p j))⁻¹ * g * t j
  have hs (j) (x : X) : s j • x ∈ B ↔ x ∈ B := by
    unfold s
    rw [mul_smul,mul_smul,hinv,he,hp,(π g).injective.eq_iff,ht]
  choose u hu using fun j => hstab (s j) (hs j)
  refine ⟨⟨fun k => u (p.symm k),p⟩,?_⟩
  rintro ⟨j,a⟩
  change g • (t j • f a • x₀) = t (p j) • f (u (p.symm (p j))*a) • x₀
  rw [p.symm_apply_apply,map_mul,mul_smul,← inv_smul_eq_iff]
  simpa only [s,mul_smul] using hu j _ (reg.maps a hx₀)

omit [Finite X] in
/-- Faithfulness gives an embedding in the wreath product by the coordinate
action. Equality of orders turns this into an equivariant group isomorphism. -/
theorem wreath_of_coordinates [Finite K] (E : Fin n × H ≃ X)
    (hw : ∀ g : K, ∃ w : Wreath H n, ∀ p, g • E p = E (coordinatePerm w p))
    (hfaith : Function.Injective (MulAction.toPermHom K X))
    (hcard : Nat.card K = Fintype.card H ^ n * n.factorial) :
    ∃ e : K ≃* Wreath H n, ∀ g p, g • E p = E (coordinatePerm (e g) p) := by
  let ρ := MulAction.toPermHom K X
  let σ := chartHom E.toEmbedding
  have hc (w : Wreath H n) (p : Fin n × H) : σ w (E p) = E (coordinatePerm w p) :=
    chart_apply E.toEmbedding w p.1 p.2
  have hsub : ρ.range ≤ σ.range := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨w,h⟩ := hw g
    refine ⟨w,Equiv.ext fun x => ?_⟩
    obtain ⟨p,rfl⟩ := E.surjective x
    exact (hc w p).trans (h p).symm
  letI : Finite (Wreath H n) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨e,he⟩ := equal_ranges ρ σ hfaith (chart_injective E.toEmbedding) hsub
    (hcard.trans (wreath_card H n).symm)
  refine ⟨e,fun g p => ?_⟩
  exact (Equiv.congr_fun (he g).symm (E p)).trans (hc _ _)

end Critical.Gaetz
