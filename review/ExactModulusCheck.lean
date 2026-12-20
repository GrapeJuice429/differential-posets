import TorsionRealization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace Referee
open TorsionRealization
noncomputable section

abbrev X := Marks (A := fun _ : Bool => Direct.four) Direct.signs
abbrev E := ZMod 2 × ZMod 2

def toBits : X ≃+ (Bool → ZMod 2) := by
  apply AddEquiv.piCongrRight
  intro i
  cases i <;> exact squareCyclicMark 2 (by decide)

lemma killed (x : X) : (2:ℕ) • x = 0 := by
  apply toBits.injective
  rw [map_nsmul,map_zero]
  funext i
  exact (by decide : ∀ t : ZMod 2, (2:ℕ) • t = 0) _

lemma exponent : 2 = AddMonoid.exponent X := by
  apply Nat.dvd_antisymm
  · let x := toBits.symm (fun _ => (1 : ZMod 2))
    have h := congrArg (fun z => toBits z false) (AddMonoid.exponent_nsmul_eq_zero x)
    simp [x,nsmul_eq_mul,ZMod.natCast_eq_zero_iff] at h
    exact h
  · exact AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr killed

lemma order : Nat.card (X × E) = 16 := by
  rw [Nat.card_prod, Nat.card_congr toBits.toEquiv, Nat.card_fun]
  simp [E,Nat.card_eq_fintype_card,ZMod.card]

def two : (AddSubgroup.torsionBy (X × E) (2:ℤ)) ≃ (X × E) where
  toFun := Subtype.val
  invFun x := ⟨x, by
    apply (AddSubgroup.torsionBy.nsmul_iff (n := 2)).mpr
    exact Prod.ext (killed x.1) (by
      change (2:ℕ) • x.2 = (0:E)
      exact (by decide : ∀ t : E, (2:ℕ) • t = 0) _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exceptional_signs :
    ∃ B : ℕ, ∀ r : ℕ, B ≤ r → 768 ∣ r →
      ∃ (P V : Type) (_ : Fintype P) (_ : Fintype V) (S : Stars r P V)
          (pin : P) (D : Bool → Layout S) (p : ℕ → ℕ),
        OneStar pin (D false) (D true) ∧
        (∀ i, Direct.direct p (D i) (Direct.signs i)) ∧
        ¬Nonempty (Isometry (Direct.signs true) (Direct.signs false)) := by
  have dim : Nat.card (AddSubgroup.torsionBy (X × E) (2:ℤ)) = 2^(2*2) :=
    (Nat.card_congr two).trans order
  have mass : 2^2 ∣ Nat.card E := by norm_num [E,Nat.card_prod,Nat.card_zmod]
  obtain ⟨B,h⟩ := Paper.displayed_modulus (A := fun _ : Bool => Direct.four)
    (E := E) (d := 8) (h := 16) (N := 2) (k := 2) Direct.signs
    exponent order.symm (by decide) dim mass (by decide) (by decide)
  refine ⟨B,?_⟩
  intro r hr d
  have lcm : Nat.lcm (6*16) (Nat.lcm (12*8^2) (2*8*2^2)) = 768 := by decide
  obtain ⟨P,V,_,_,S,pin,D,p,each,direct⟩ := h r hr (by rwa [lcm])
  obtain ⟨a,b,c,_⟩ := each false true
  exact ⟨P,V,inferInstance,inferInstance,S,pin,D,p,⟨a,b,c⟩,direct,Direct.inequivalent.2⟩

#print axioms exceptional_signs

end
end Referee
