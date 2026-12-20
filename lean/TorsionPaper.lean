import MarkedRealization
import MarkedDirect
import TorsionAmbient

/-! # The marked realization theorem in coordinates on ordinary orders -/
namespace TorsionRealization.Paper
open Matrix Differential TorsionRealization
open scoped Classical
noncomputable section

theorem infinite_order {r : ℕ} {p : ℕ → ℕ} {X : Type*} [PartialOrder X]
    (o : Ordinary r p X) : Infinite X := by
  have positive (n : ℕ) : 0 < p n := by
    induction n with
    | zero => rw [o.singleton]; decide
    | succ n ih => have := o.gap_floor n; omega
  apply Infinite.of_injective (fun n => o.level n ⟨0,positive n⟩)
  intro a b eq
  exact (o.height_level _ _).symm.trans ((congrArg o.height eq).trans (o.height_level _ _))

variable {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)]
variable {E : Type} [AddCommGroup E] [Finite E]
/-- No coordinate data need be supplied. The numerical binary-dimension condition
suffices for all the stated large multiples, preserving actual pairings and markings. -/
theorem displayed_modulus [Finite I] [∀ i, Finite (A i)]
    (Y : ∀ i, Marked (A i)) {d h N k : ℕ}
    (hN : N = AddMonoid.exponent (∀ i, (Y i).H))
    (hh : h = Nat.card ((∀ i, (Y i).H) × E))
    (hk : 0 < k)
    (dim : Nat.card (AddSubgroup.torsionBy ((∀ i, (Y i).H) × E) (2:ℤ)) = 2^(2*k))
    (mass : N^2 ∣ Nat.card E) (hd : 8 ≤ d) (dv : N ∣ d) :
    ∃ B : ℕ, ∀ r : ℕ, B ≤ r →
      Nat.lcm (6*h) (Nat.lcm (12*d^2) (2*d*N^2)) ∣ r →
      ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
        (pin : P) (D : I → Layout S) (p : ℕ → ℕ),
        (∀ i j, (∀ q, q ≠ pin → (D j).family q = (D i).family q) ∧
          (∃ σ : Equiv.Perm V, (∀ v ∉ S.star pin, σ v = v) ∧
            (D j).family pin = rename σ ((D i).family pin)) ∧
          (D j).extra = (D i).extra ∧
          (D i).Cᵀ * (D i).C = (D j).Cᵀ * (D j).C) ∧
        ∀ i, Direct.direct p (D i) (Y i) := by
  subst N h
  letI := Fintype.ofFinite E
  let H := Marks Y × E
  obtain ⟨t,⟨e⟩⟩ := Direct.binary_coords H
  have size := Nat.card_congr e.toEquiv
  rw [Nat.card_eq_fintype_card (α := Fin t → ZMod 2),Fintype.card_fun,Fintype.card_fin,ZMod.card] at size
  have eq : t = 2*k := Nat.pow_right_injective (by decide : 2 ≤ 2) (size.symm.trans dim)
  subst t
  rw [Nat.card_eq_fintype_card] at mass
  obtain ⟨B,ready⟩ := simultaneous_modulus Y E hk e mass hd dv
  refine ⟨B,?_⟩
  intro r hr hr'
  obtain ⟨P,V,_,_,S,pin,L,_,each⟩ := ready r hr hr'
  choose D hD using each
  refine ⟨P,V,inferInstance,inferInstance,S,pin,D,L.sizes,?_,?_⟩
  · intro i j
    let h := Direct.between (hD i).1 (hD j).1
    exact ⟨h.same,h.changed,h.singleton,(D i).same_gram (D j)⟩
  · exact fun i => Direct.actual (hD i).2.2.2.2.2

/-- A characterization that mentions neither the canonical Marked record nor
its designated subgroup. It uses ordinary covers, the integer image of Cx,
the literal rational dot product, and integrality of x. -/
theorem literal_iff {G : Type} [AddCommGroup G] (b : G →+ G →+ QZ) (H : AddSubgroup G) :
    (∃ (r : ℕ) (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
      (f : Direct.torsion (Direct.incidenceZ o 2 * (Direct.incidenceZ o 2)ᵀ) ≃+ G),
      Infinite X ∧
      (∀ x y : R (Direct.incidenceZ o 2),
      b (f (toG _ (ordinary_prefix o).injective x)) (f (toG _ (ordinary_prefix o).injective y)) =
        qz (∑ i, x.val i * y.val i)) ∧
      (∀ x : R (Direct.incidenceZ o 2),
      f (toG _ (ordinary_prefix o).injective x) ∈ H ↔
        ∃ z : Fin (p 2) → ℤ, ∀ i, (z i : ℚ) = x.val i)) ↔
      Finite G ∧ (∀ x y, b x y = b y x) ∧ Function.Bijective b ∧
      (∀ x, x ∈ H ↔ ∀ y : H, b x y = 0) := by
  rw [← realization_iff]
  constructor
  · rintro ⟨r,p,X,po,o,f,_,pair,mark⟩
    refine ⟨r,p,X,po,o,f,?_,?_⟩
    · intro a c
      obtain ⟨x,rfl⟩ := toG_surjective _ (ordinary_prefix o).injective a
      obtain ⟨y,rfl⟩ := toG_surjective _ (ordinary_prefix o).injective c
      exact (pair x y).trans (gramForm_toG _ (ordinary_prefix o).injective x y).symm
    · intro a
      obtain ⟨x,rfl⟩ := toG_surjective _ (ordinary_prefix o).injective a
      refine (mark x).trans (Iff.trans ?_ (toG_mem_mark _ (ordinary_prefix o).injective x).symm)
      constructor
      · rintro ⟨z,hz⟩; exact ⟨z,Subtype.ext (funext hz)⟩
      · rintro ⟨z,rfl⟩; exact ⟨z,fun _ => rfl⟩
  · rintro ⟨r,p,X,po,o,f,pair,mark⟩
    refine ⟨r,p,X,po,o,f,infinite_order o,?_,?_⟩
    · exact fun x y => (pair _ _).trans (gramForm_toG _ (ordinary_prefix o).injective x y)
    · intro x
      refine (mark _).trans ((toG_mem_mark _ (ordinary_prefix o).injective x).trans ?_)
      constructor
      · rintro ⟨z,rfl⟩; exact ⟨z,fun _ => rfl⟩
      · rintro ⟨z,hz⟩; exact ⟨z,Subtype.ext (funext hz)⟩

end
end TorsionRealization.Paper
