import TowerLabels

/-!
# Infinite dual towers and the standard wreath tower

Only the defining ring identity, injectivity, positivity of the parameter
and the trivial bottom group are supplied to the general theorem. Every
other property of the system is proved from these hypotheses.
-/

noncomputable section
namespace Critical
open Gaetz Virtual Characters
open scoped Classical

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

structure DualTower (i : ∀ n, G n →* G (n+1)) (r : ℕ) : Prop where
  bottom : Fintype.card (G 0) = 1
  injective : ∀ n, Function.Injective (i n)
  positive : 0 < r
  relation : RingDual i r

namespace DualTower
variable (T : DualTower i r)

include T in
theorem classification :
    Fintype.card (G 1) = r ∧ ∃ e : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, e (n+1) (i n x) = stdIncl (G 1) n (e n x) :=
  T.relation.classification T.bottom T.injective T.positive

def labeling : Labeling i (Nat.card (ConjClasses (G 1))) :=
  Classical.choice (labeling_of_branching T.bottom
    (T.relation.branching T.bottom T.injective T.positive))

def system : System (fun n => Virtual (G n)) r where
  U n := ind (i n)
  D n := res (i n)
  split := T.labeling.split
  onto := T.labeling.onto
  start := T.relation.1
  step := T.relation.2

include T

theorem ranks_eq : ranks (fun n => Virtual (G n)) =
    Young.ranks (Nat.card (ConjClasses (G 1))) := T.labeling.ranks_eq

theorem rank_zero : ranks (fun n => Virtual (G n)) 0 = 1 := by
  rw [T.ranks_eq,Young.ranks_zero]

theorem index (n : ℕ) : Nat.card (Cosets (i n)) = r*(n+1) :=
  index_eq T.injective (ringDual_iff.mp T.relation) n

theorem fixed_one_eq (n : ℕ) : fixed (i n) 1 = r*(n+1) := by
  rw [fixed_one,T.index]

omit T in
theorem fixed_conj (n : ℕ) (x g : G (n+1)) :
    fixed (i n) (g⁻¹*x*g) = fixed (i n) x := by
  have h := moved_conj (i n) x g
  unfold moved at h
  have := fixed_le (i n) (g⁻¹*x*g)
  have := fixed_le (i n) x
  omega

theorem fixed_value (n : ℕ) (x : G (n+1)) :
    ∃ j : ℕ, j ≤ n+1 ∧ fixed (i n) x = r*j := by
  induction n with
  | zero =>
    by_cases h : x = 1
    · exact ⟨1,le_rfl,h ▸ T.fixed_one_eq 0⟩
    exact ⟨0,Nat.zero_le _,by rw [first_fixed_eq_zero T.bottom h,mul_zero]⟩
  | succ n ih =>
    by_cases h : fixed (i (n+1)) x = 0
    · exact ⟨0,Nat.zero_le _,by rw [h,mul_zero]⟩
    obtain ⟨g,y,hy⟩ := (fixed_pos_iff _ _).mp (Nat.pos_of_ne_zero h)
    obtain ⟨j,hj,he⟩ := ih y
    refine ⟨j+1,Nat.succ_le_succ hj,?_⟩
    rw [← fixed_conj (i := i) _ x g,hy,fixed_succ T.injective (ringDual_iff.mp T.relation),
      he,Nat.mul_succ]

theorem fixed_value_lt (n : ℕ) (x : G (n+1)) (h : x ≠ 1) :
    ∃ j : ℕ, j < n+1 ∧ fixed (i n) x = r*j := by
  obtain ⟨j,hj,he⟩ := T.fixed_value n x
  refine ⟨j,lt_of_le_of_ne hj ?_,he⟩
  intro hj'
  apply h
  apply (moved_eq_zero_iff T.bottom T.injective (ringDual_iff.mp T.relation) n x).mp
  rw [moved,T.index,he,hj',Nat.sub_self]

end DualTower

/-- The finite enumeration used for each level of the standard tower. -/
scoped instance wreathLevels (H : Type) [Group H] [Fintype H] (n : ℕ) :
    Fintype (Wreath H n) := wreathFintype H n

namespace Standard
variable (H : Type) [Group H] [Fintype H]

theorem order (n : ℕ) : Fintype.card (Wreath H n) = Fintype.card H ^ n * n.factorial := by
  rw [← Nat.card_eq_fintype_card,wreath_card]

theorem bottom : Fintype.card (Wreath H 0) = 1 := by simp [order]

theorem first : Fintype.card (Wreath H 1) = Fintype.card H := by simp [order]

def firstEquiv : H ≃* Wreath H 1 where
  toFun x := ⟨fun _ => x,1⟩
  invFun y := y.left 0
  left_inv _ := rfl
  right_inv y := by
    apply SemidirectProduct.ext
    · funext j
      exact congrArg y.left (Subsingleton.elim 0 j)
    · exact Subsingleton.elim _ _
  map_mul' _ _ := rfl

theorem colors : Nat.card (ConjClasses (Wreath H 1)) = Nat.card (ConjClasses H) := by
  rw [← card_irreducibles,← card_irreducibles]
  exact (Nat.card_congr (charEquiv (firstEquiv H))).symm

/-- Unconditional duality, including all nonabelian bases. -/
theorem tower : DualTower (stdIncl H) (Fintype.card H) := by
  obtain ⟨L⟩ := labeling_of_branching (i := stdIncl H) (bottom H) (standard_wreath_branching H)
  refine ⟨bottom H,stdIncl_injective H,Fintype.card_pos,?_⟩
  rw [← first H]
  exact L.dual

theorem ranks_eq : ranks (fun n => Virtual (Wreath H n)) =
    Young.ranks (Nat.card (ConjClasses H)) := by
  rw [(tower H).ranks_eq,colors]

end Standard
end Critical
