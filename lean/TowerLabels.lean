import TowerDual
import TowerSplit

/-!
# Recovering the actual colors and weights

The first branching matrix identifies a color with a base irreducible and
the edge multiplicity with its degree. The trivial representation then
gives a unit weight even for a nonabelian base.
-/

noncomputable section
namespace Critical
open Gaetz Characters Virtual
open scoped Classical

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r c : ℕ}

/-- A labeling of the irreducibles by diagrams colored by the base irreducibles. -/
structure Labeling (i : ∀ n, G n →* G (n+1)) (c : ℕ) where
  base : Fin c ≃ IrreducibleCharacter (G 1)
  labels : ∀ n, IrreducibleCharacter (G n) ≃ DiagramsAt c n
  edges : ∀ n χ ψ, branching (i n) χ ψ =
    diagramEdges (fun j => charDegree (base j)) (labels n χ) (labels (n+1) ψ)

theorem labeling_of_branching (h₀ : Fintype.card (G 0) = 1) (h : HasYoungBranching i) :
    Nonempty (Labeling i (Nat.card (ConjClasses (G 1)))) := by
  obtain ⟨k,d,f,_,hf⟩ := h
  let b := (Equiv.ofBijective coloredBox (coloredBox_bijective k)).trans (f 1).symm
  have he (j : Fin k) : f 1 (b j) = coloredBox j := (f 1).apply_symm_apply _
  have hd : d = fun j => charDegree (b j) := by
    funext j
    have h := hf 0 (trivialChar (G 0)) (b j)
    rw [branching_zero _ h₀,charDegree_one,empty_unique (f 0 _),he,first_edge] at h
    exact_mod_cast h.symm
  have hc : Nat.card (ConjClasses (G 1)) = k := by
    rw [← card_irreducibles, ← Nat.card_congr b, Nat.card_fin]
  rw [hc]
  rw [hd] at hf
  exact ⟨⟨b,f,hf⟩⟩

namespace Labeling
variable (L : Labeling i c)

def d : Fin c → ℕ := fun j => charDegree (L.base j)

theorem positive (j : Fin c) : 0 < L.d j := charDegree_pos _

theorem content : Young.content L.d = 1 := by
  obtain ⟨j,hj⟩ := L.base.surjective (trivialChar (G 1))
  have hd : L.d j = 1 := by
    apply Nat.cast_injective (R := ℂ)
    rw [d,hj,← charDegree_one,Nat.cast_one]
    rfl
  exact Nat.eq_one_of_dvd_one (hd ▸ Finset.gcd_dvd (Finset.mem_univ j) : Young.content L.d ∣ 1)

theorem parameter : Young.parameter L.d = Fintype.card (G 1) :=
  (L.base.sum_comp (fun χ => charDegree χ ^ 2)).trans sum_degree_squares

theorem entry (n : ℕ) (χ : IrreducibleCharacter (G n)) (ψ : IrreducibleCharacter (G (n+1))) :
    multiplicity (i n) ψ χ = Young.weight L.d (L.labels n χ).val (L.labels (n+1) ψ).val := by
  apply Int.cast_injective (α := ℂ)
  rw [multiplicity_cast,Young.weight_cast,L.edges]
  rfl

def coord (n : ℕ) : Virtual (G n) ≃ₗ[ℤ] Young.Level c n where
  toFun x := x ∘ (L.labels n).symm
  invFun x := x ∘ L.labels n
  left_inv x := funext fun χ => congrArg x ((L.labels n).symm_apply_apply χ)
  right_inv x := funext fun A => congrArg x ((L.labels n).apply_symm_apply A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coord_labels (n : ℕ) (x : Virtual (G n)) (χ : IrreducibleCharacter (G n)) :
    L.coord n x (L.labels n χ) = x χ :=
  congrArg x ((L.labels n).symm_apply_apply χ)

theorem coord_ind (n : ℕ) (x : Virtual (G n)) :
    L.coord (n+1) (ind (i n) x) = Young.up L.d n (L.coord n x) := by
  funext B
  obtain ⟨ψ,rfl⟩ := (L.labels (n+1)).surjective B
  rw [coord_labels,ind_apply]
  change _ = ∑ A : DiagramsAt c n, Young.weight L.d A.val (L.labels (n+1) ψ).val * L.coord n x A
  rw [← (L.labels n).sum_comp
    (fun A => Young.weight L.d A.val (L.labels (n+1) ψ).val * L.coord n x A)]
  apply Finset.sum_congr rfl
  intro χ _
  rw [L.entry,coord_labels]

theorem coord_res (n : ℕ) (x : Virtual (G (n+1))) :
    L.coord n (res (i n) x) = Young.down L.d n (L.coord (n+1) x) := by
  funext A
  obtain ⟨χ,rfl⟩ := (L.labels n).surjective A
  rw [coord_labels,res_apply]
  change _ = ∑ B : DiagramsAt c (n+1), Young.weight L.d (L.labels n χ).val B.val * L.coord (n+1) x B
  rw [← (L.labels (n+1)).sum_comp
    (fun B => Young.weight L.d (L.labels n χ).val B.val * L.coord (n+1) x B)]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [L.entry,coord_labels]

include L in
theorem ranks_eq : ranks (fun n => Virtual (G n)) = Young.ranks c := by
  funext n
  rw [← Young.level_ranks]
  exact (L.coord n).finrank_eq

include L in
theorem split (n : ℕ) :
    ∃ T : Virtual (G (n+1)) →ₗ[ℤ] Virtual (G n), T.comp (ind (i n)) = LinearMap.id := by
  obtain ⟨T,hT⟩ := Young.up_split L.content n
  refine ⟨(L.coord n).symm.toLinearMap.comp (T.comp (L.coord (n+1)).toLinearMap),?_⟩
  apply LinearMap.ext
  intro x
  change (L.coord n).symm (T (L.coord (n+1) (ind (i n) x))) = x
  rw [coord_ind, ← LinearMap.comp_apply, hT, LinearMap.id_apply, LinearEquiv.symm_apply_apply]

include L in
theorem onto (n : ℕ) : Function.Surjective (res (i n)) := by
  intro x
  obtain ⟨y,hy⟩ := Young.down_onto L.content n (L.coord n x)
  refine ⟨(L.coord (n+1)).symm y,(L.coord n).injective ?_⟩
  rw [coord_res,LinearEquiv.apply_symm_apply,hy]

include L in
theorem dual : RingDual i (Fintype.card (G 1)) := by
  rw [← L.parameter]
  constructor
  · apply LinearMap.ext
    intro x
    apply (L.coord 0).injective
    rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,map_smul,
      coord_res,coord_ind]
    exact LinearMap.congr_fun (Young.system L.d L.content).start _
  intro n
  apply LinearMap.ext
  intro x
  apply (L.coord (n+1)).injective
  rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.id_apply,map_add,map_smul,coord_res,coord_ind,coord_ind,coord_res]
  exact LinearMap.congr_fun ((Young.system L.d L.content).step n) _

end Labeling
end Critical
