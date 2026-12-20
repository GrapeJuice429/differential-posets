import MarkedDistinct
import TorsionBinaryClasses

/-!
# An application of the displayed modulus to the four binary pairings

Choose one marked group for each of the four residues. Their marked
subgroups have product of order 16 and exponent 2. The auxiliary group
C₂ × C₂ gives order 64 and binary dimension 6. Taking d = 8 makes
the displayed modulus 768. The switch is genuine for each distinct pair.
-/

namespace TorsionRealization.Binary
open RankOne Direct Matrix
open scoped Classical
noncomputable section

private theorem representatives (j : ZMod 4) :
    ∃ (G : Type) (_ : AddCommGroup G) (Y : Marked G), HasResidue Y j ∧ Finite G := by
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = -1) j with rfl | rfl | rfl | rfl
  · exact ⟨_, _, plane 2 (by decide) 0, by simpa using plane_residue 0, inferInstance⟩
  · exact ⟨_, _, _, positive_residue, inferInstance⟩
  · exact ⟨_, _, plane 2 (by decide) 1, by simpa using plane_residue 1, inferInstance⟩
  · exact ⟨_, _, _, negative_residue, inferInstance⟩

private theorem progression {G : ZMod 4 → Type} [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]
    (Y : ∀ i, Marked (G i)) (h : ∀ i, HasResidue (Y i) i) :
    ∃ B : ℕ, ∀ r : ℕ, B ≤ r → 768 ∣ r → TogetherMarked r Y := by
  let e : Marks Y ≃+ (ZMod 4 → ZMod 2) :=
    AddEquiv.piCongrRight fun i => (h i).choose.coords.trans (unitCoords 2).symm
  have kill (x : Marks Y) : (2 : ℕ) • x = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero]
    funext i
    exact (by decide : ∀ t : ZMod 2, (2:ℕ) • t = 0) _
  have exp : AddMonoid.exponent (Marks Y) = 2 := by
    apply Nat.dvd_antisymm (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr kill)
    let x := e.symm (fun _ => (1 : ZMod 2))
    have hx := congrArg (fun z => e z 0) (AddMonoid.exponent_nsmul_eq_zero x)
    simpa [x,nsmul_eq_mul,ZMod.natCast_eq_zero_iff] using hx
  let E := ZMod 2 × ZMod 2
  have order : Nat.card (Marks Y × E) = 64 := by
    rw [Nat.card_prod, Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [E,Nat.card_eq_fintype_card,ZMod.card]
  let two : Two (Marks Y × E) ≃ (Marks Y × E) :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, (pair_member _ _).mpr ⟨kill _, by
        exact (by decide : ∀ t : E, (2:ℕ) • t = 0) _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨t,⟨coords⟩⟩ := binary_coords (Marks Y × E)
  have size := (Nat.card_congr coords.toEquiv).symm.trans ((Nat.card_congr two).trans order)
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card] at size
  have eq : t = 2*3 := Nat.pow_right_injective (by decide : 2 ≤ 2) size
  subst t
  have mass : AddMonoid.exponent (Marks Y)^2 ∣ Fintype.card E := by
    rw [exp]
    simp [E,ZMod.card]
  have p := simultaneous_modulus Y E (d := 8) (k := 3) (by decide) coords mass
    (by decide) (by rw [exp]; decide)
  rw [order,exp] at p
  exact p

/-- All four marked types, with the same lower ranks and every change
confined to a single star, on every sufficiently large multiple of 768. -/
theorem four_one_star :
    ∃ B : ℕ, ∀ r : ℕ, B ≤ r → 768 ∣ r →
      ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
        (pin : P) (D : ZMod 4 → Layout S) (p : ℕ → ℕ),
        (∀ j, OnRanks p (D j) ∧ HasResidue (gramMarked (D j).C (D j).injective) j) ∧
        ∀ i j, i ≠ j → OneStar pin (D i) (D j) ∧
          (D i).Cᵀ * (D i).C = (D j).Cᵀ * (D j).C ∧ (D i).family pin ≠ (D j).family pin ∧
          ∀ (f : (D i).Top ≃ (D j).Top) (g : V ≃ V), ∃ a b, (D j).C (f a) (g b) ≠ (D i).C a b := by
  choose G group Y res fin using representatives
  letI : ∀ i, AddCommGroup (G i) := group
  letI : ∀ i, Finite (G i) := fin
  obtain ⟨B,ready⟩ := progression Y res
  refine ⟨B,?_⟩
  intro r hr dv
  obtain ⟨P,V,_,_,S,pin,L,_,each⟩ := ready r hr dv
  choose D step sizes gram _ iso _ using each
  refine ⟨P,V,inferInstance,inferInstance,S,pin,D,L.sizes,?_,?_⟩
  · exact fun j => ⟨sizes j,(res j).map (iso j).some.symm⟩
  intro i j ne
  have one := Direct.between (step i) (step j)
  exact ⟨one,(gram i).symm.trans (gram j),
    genuine_switch one (iso i).some (iso j).some (fun f => ne ((residue_classification
      (res i) (res j)).mp f))⟩

end
end TorsionRealization.Binary
