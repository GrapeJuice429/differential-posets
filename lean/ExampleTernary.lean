import ExampleTernaryGroup
import SmallNorm
import TorsionTransfer

/-!
# An ordinary poset with ternary torsion on ranks (1,12,90,580)

The signed integral witness has norm 66. It lies in the image of the
transpose. Its third gives a dual lift, and the marked pairing is the
hyperbolic ternary plane.
-/
namespace TorsionRealization
open Finset Graph Matrix Differential
open scoped Classical
noncomputable section

namespace RankOne
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] {n : ℕ}

lemma transpose_lattice (C : Matrix B V ℤ) (e : Cok Cᵀ ≃+ ZMod n) (v : V → ℤ)
    (hv : ∀ i, (v i : ZMod n) = e (cls C i)) (z : V → ℤ) :
    z ∈ LinearMap.range Cᵀ.mulVecLin ↔ ((z ⬝ᵥ v : ℤ) : ZMod n) = 0 := by
  have eq : e ((LinearMap.range Cᵀ.mulVecLin).mkQ z) = ((z ⬝ᵥ v : ℤ) : ZMod n) := by
    rw [← Presentation.sum_cls,map_sum,dotProduct,Int.cast_sum]
    exact sum_congr rfl fun i _ => by rw [map_zsmul,← hv,zsmul_eq_mul,Int.cast_mul]
  rw [← eq,map_eq_zero_iff e e.injective]
  exact (Submodule.Quotient.mk_eq_zero _).symm

end RankOne

namespace TwelveTernary

def signed (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1

def witness : Vertex → ℤ := signed ∘ label

lemma cast_witness (i : Vertex) : (witness i : ZMod 3) = label i :=
  (by decide : ∀ x : ZMod 3, (signed x : ZMod 3) = x) _

theorem norm : RankOne.norm witness = 66 := by
  have sq (i : Vertex) : witness i * witness i = if label i ≠ 0 then 1 else 0 :=
    (by decide : ∀ x : ZMod 3, signed x * signed x = if x ≠ 0 then 1 else 0) _
  unfold RankOne.norm
  simp_rw [sq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have e : univ.filter (fun i => label i ≠ 0) = Small.active label := by ext; simp
  rw [e,label_weight]
  norm_num

theorem lattice (z : Vertex → ℤ) :
    z ∈ LinearMap.range Cᵀ.mulVecLin ↔ ((z ⬝ᵥ witness : ℤ) : ZMod 3) = 0 := by
  obtain ⟨e,he⟩ := identify
  exact RankOne.transpose_lattice C e witness (fun i => (cast_witness i).trans (he i).symm) z

theorem in_lattice : witness ∈ LinearMap.range Cᵀ.mulVecLin := by
  rw [lattice,show witness ⬝ᵥ witness = 66 from norm]
  decide

theorem plane :
    Nonempty (Isometry (gramMarked C differential.injective) (RankOne.plane 3 (by decide) 0)) := by
  obtain ⟨e,he⟩ := identify
  exact RankOne.odd_plane C differential.injective e witness
    (fun i => (cast_witness i).trans (he i).symm) (by decide) (by decide) (by rw [norm]; decide)

theorem realize :
    ∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary 12 p X),
      p 0 = 1 ∧ p 1 = 12 ∧ p 2 = 90 ∧ p 3 = 580 ∧
      (∀ n, p (n+4) = p (n+2) + 12 * p (n+3)) ∧
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 3) ∧
      Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 3 (by decide) 0)) := by
  obtain ⟨p,X,po,o,a,b,c,_,_,hr,_,⟨f⟩⟩ := differential.occurs.upZ differential.injective
  obtain ⟨g⟩ := plane
  let t := f.trans g
  have sz2 : p 2 = 90 := by rw [← Fintype.card_fin (p 2),← Fintype.card_congr b,vertex_count]
  have sz3 : p 3 = 580 := by rw [← Fintype.card_fin (p 3),← Fintype.card_congr c,upper_count]
  refine ⟨p,X,po,o,?_,ordinary_points o,sz2,sz3,hr,?_,⟨t⟩⟩
  · exact o.singleton
  · exact ⟨((torMark _ (ordinary_prefix o).injective).trans t.markEquiv).trans
      (RankOne.planeMark 3 (by decide) 0)⟩

end TwelveTernary
end
end TorsionRealization
