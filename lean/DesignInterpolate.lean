import DesignInterpolateAdjacent
import DesignInterpolateGlue
import DesignGDDMaster
import Mathlib.Data.Nat.ModEq

/-!
# Interpolation from a progression and residue seeds

Truncate one column of a transversal design and inflate every remaining
point by `g`. Two adjacent uniform designs fill the transversals. The
columns receive their own punctured designs with a common spare point.
A bounded selection of seeds supplies the short column.
-/

noncomputable section
namespace TorsionRealization.Design
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {R : I → I → Prop} {d k g s t : ℕ}

private lemma across_columns {A : Type} [Fintype A]
    (C : GDD.Code (Fin (k+1)) 2 A) (S : Finset A)
    (hk : GDD.Uniform d k g) (hk' : GDD.Uniform d (k+1) g) :
    Has d (fun x y : GDD.active k S × Fin g => x.1.val.1 ≠ y.1.val.1) := by
  let B (f : Fin 2 → A) := GDD.master C S (.inr f)
  have fill (f) : GDD.Uniform d (B f).card g := by
    unfold B
    rw [GDD.trans_card]
    split <;> assumption
  have diff (x y : GDD.active k S) (f) (hne : x ≠ y) (hx : x ∈ B f) (hy : y ∈ B f) :
      x.val.1 ≠ y.val.1 := by
    intro he
    have a := (GDD.mem_trans C S).mp hx
    rw [he,(GDD.mem_trans C S).mp hy] at a
    exact hne (Subtype.ext (Prod.ext he a.symm))
  have cover := Has.collect (fun f => GDD.fill_one _ _ (fill f)) (fun f u x y hx hy =>
    (C.pair (diff _ _ f hx.1 hx.2.1 hx.2.2) x.1.val.2 y.1.val.2).unique
      ⟨(GDD.mem_trans C S).mp hx.2.1,(GDD.mem_trans C S).mp hx.2.2⟩
      ⟨(GDD.mem_trans C S).mp hy.2.1,(GDD.mem_trans C S).mp hy.2.2⟩)
  apply cover.mono_eq
  intro x y
  constructor
  · exact fun ⟨f,ne,hx,hy⟩ => diff _ _ f ne hx hy
  · intro ne
    obtain ⟨f,⟨hx,hy⟩,_⟩ := C.pair ne x.1.val.2 y.1.val.2
    exact ⟨f,fun h => ne (congrArg (fun u : GDD.active k S => u.val.1) h),
      (GDD.mem_trans C S).mpr hx,(GDD.mem_trans C S).mpr hy⟩

theorem FullCovered.truncate (hs : 0 < s) (hdiv : GDD.factor (k+1) ∣ s) (ht : t ≤ s)
    (hk : GDD.Uniform d k g) (hk' : GDD.Uniform d (k+1) g)
    (large : FullCovered d (s*g) R) (small : FullCovered d (t*g) R) :
    FullCovered d ((k*s+t)*g) R := by
  obtain ⟨A,_,_,ha,⟨C⟩⟩ := GDD.alphabet (Fin (k+1)) 2 hs (by simpa using hdiv)
  have hex : ((univ : Finset A).powersetCard t).Nonempty :=
    card_pos.mp (by rw [card_powersetCard,card_univ,ha]; exact Nat.choose_pos ht)
  obtain ⟨S,hS⟩ := hex
  have hcard := (mem_powersetCard.mp hS).2
  let c (x : GDD.active k S × Fin g) := x.1.val.1
  have groups (i : Fin (k+1)) : FullCovered d (Fintype.card {x // c x = i}) R := by
    have eq : (univ.filter fun x => c x = i) =
        GDD.master C S (.inl i) ×ˢ (univ : Finset (Fin g)) := by
      ext x
      simp [c]
    rw [Fintype.card_subtype,eq,card_product,Finset.card_fin,GDD.group_card,hcard,ha]
    split <;> assumption
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,GDD.active_card,ha,hcard]
    using FullCovered.glue c groups (across_columns C S hk hk')

theorem interpolate (hd : 3 ≤ d) (hp : 0 < Fintype.card I) (hw : d-1 ∣ Fintype.card I)
    (prog : ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, 0 < n → L ∣ n → FullCovered d n R)
    (seeds : ∀ M z : ℕ, 0 < M → Fintype.card I ∣ z →
      ∃ b : ℕ, 0 < b ∧ b ≡ z [MOD M] ∧ FullCovered d b R)
    (pair : ∃ k : ℕ, 0 < k ∧ GDD.Uniform d k (d-1) ∧ GDD.Uniform d (k+1) (d-1)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Fintype.card I ∣ n → FullCovered d n R := by
  obtain ⟨L,hL,large⟩ := prog
  obtain ⟨k,hk,h₁,h₂⟩ := pair
  let p := Fintype.card I
  let μ := L * GDD.factor (k+1)
  let M := k * μ * (d-1)
  have hg : 0 < d-1 := by omega
  have hμ : 0 < μ := Nat.mul_pos hL (GDD.factor_pos _)
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hk hμ) hg
  choose b pos res small using fun i : Fin M => seeds M (p*i.val) hM (dvd_mul_right _ _)
  let B := ∑ i, b i
  refine ⟨M*(B+p)+B,?_⟩
  intro n hn dn
  obtain ⟨q,rfl⟩ := dn
  let r : Fin M := ⟨q%M,Nat.mod_lt q hM⟩
  have mod : b r ≡ p*q [MOD M] := (res r).trans ((Nat.mod_modEq q M).mul_left p)
  have hb : b r ≤ B := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  change M*(B+p)+B ≤ p*q at hn
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : b r ≤ p*q)).mp mod
  have ub : B+p ≤ u := Nat.le_of_mul_le_mul_left (by omega : M*(B+p) ≤ M*u) hM
  let s := μ*u
  have hs : 0 < s := Nat.mul_pos hμ (by unfold p at ub; omega)
  have sdiv : GDD.factor (k+1) ∣ s := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hsL : L ∣ s*(d-1) := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have db : d-1 ∣ b r := (mod.dvd_iff (dvd_mul_left _ _)).mpr (dvd_mul_of_dvd_left hw _)
  obtain ⟨t,ht⟩ := db
  rw [Nat.mul_comm] at ht
  have ts : t ≤ s := calc
    t ≤ t*(d-1) := Nat.le_mul_of_pos_right _ hg
    _ = b r := ht.symm
    _ ≤ u := by omega
    _ ≤ s := Nat.le_mul_of_pos_left _ hμ
  have eq : p*q = (k*s+t)*(d-1) := by
    calc
      p*q = M*u+b r := by omega
      _ = (k*s+t)*(d-1) := by unfold M s; rw [ht]; ring
  change FullCovered d (p*q) R
  rw [eq]
  exact FullCovered.truncate hs sdiv ts h₁ h₂ (large _ (Nat.mul_pos hs hg) hsL)
    (ht ▸ small r)

end TorsionRealization.Design
