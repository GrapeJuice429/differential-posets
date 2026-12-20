/-
Adapted from Ali Uyar, “Gaetz's conjecture on r-dual towers of finite groups,
proved in Lean 4” (2026). The statement is credited to @romechenko.
Source: https://github.com/aliuyar1234/open-math-agents/tree/f8f9b1999cda7afdac18c72cb1bc86382e5a703f
Files: statements/arxiv-1803.11168.lean and proofs/arxiv-1803.11168.lean
License: Apache 2.0. See TowerUyar-LICENSE.txt.
Changes: split and reorganized the proof, ported it to Lean and mathlib
4.24.0, and placed it in the Critical namespace. No theorem statement
from the original statement file is imported as a hypothesis.
-/
import TowerUyarDefs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Order.KonigLemma
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Critical

namespace Critical.Gaetz

variable {K X C : Type} [Group K] [MulAction K X] [MulAction K C]

/-- Independently prescribe one image point in each of finitely many fibers. -/
theorem adjust_fibers (S : Subgroup K) (pr : X → C) (I : Finset C)
    (localMove : ∀ c ∈ I, ∀ x y, pr x = c → pr y = c → ∃ k ∈ S,
      k • x = y ∧ (∀ z, pr z ≠ c → k • z = z) ∧ ∀ d ∈ I, k • d = d)
    (v w : C → X) (hv : ∀ c ∈ I, pr (v c) = c) (hw : ∀ c ∈ I, pr (w c) = c) :
    ∃ k ∈ S, (∀ c ∈ I, k • v c = w c) ∧ ∀ d ∈ I, k • d = d := by
  classical
  have aux (J : Finset C) (sub : J ⊆ I) : ∃ k ∈ S,
      (∀ c ∈ J, k • v c = w c) ∧ (∀ c ∈ I, c ∉ J → k • v c = v c) ∧ ∀ d ∈ I, k • d = d := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1,S.one_mem,by simp,by simp,by simp⟩
    | @insert c J hc ih =>
      have hI := sub (Finset.mem_insert_self c J)
      obtain ⟨k,hk,hJ,hr,hfix⟩ := ih ((Finset.subset_insert _ _).trans sub)
      obtain ⟨l,hl,hc',hother,hfix'⟩ := localMove c hI _ _ (hv c hI) (hw c hI)
      refine ⟨l*k,S.mul_mem hl hk,?_,?_,fun d hd => by rw [mul_smul,hfix d hd,hfix' d hd]⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · rw [mul_smul,hr _ hI hc,hc']
        · rw [mul_smul,hJ d hd,hother]
          rw [hw d (sub (Finset.mem_insert_of_mem hd))]
          exact fun e => hc (e ▸ hd)
      · intro d hd hne
        rw [mul_smul,hr d hd (fun h => hne (Finset.mem_insert_of_mem h)),hother]
        rw [hv d hd]
        exact fun e => hne (e ▸ Finset.mem_insert_self c J)
  obtain ⟨k,hk,h1,_,h2⟩ := aux I Finset.Subset.rfl
  exact ⟨k,hk,h1,h2⟩

/-- Count a subgroup by the ordered images of points selected in the fibers.
The prescribed set P can be the whole symmetric group or a point stabilizer. -/
theorem frame_lower_bound [Fintype C] [Finite X] [Finite K] (S : Subgroup K)
    (pr : X → C) (he : ∀ (k : K) x, pr (k • x) = k • pr x)
    (P : Set (Equiv.Perm C)) (v : C → X) (hv : ∀ c, pr (v c) = c)
    (r : ℕ) (hb : ∀ c, Nat.card {x // pr x = c} = r)
    (hperm : ∀ p ∈ P, ∃ k ∈ S, ∀ c, k • c = p c)
    (localMove : ∀ c : C, ∀ x y, pr x = c → pr y = c → ∃ k ∈ S,
      k • x = y ∧ (∀ z, pr z ≠ c → k • z = z) ∧ ∀ d : C, k • d = d) :
    Nat.card P * r ^ Fintype.card C ≤ Nat.card S := by
  classical
  let T := P × ((c : C) → {x // pr x = c})
  have hit (t : T) : ∃ k : S, (∀ c : C, k.val • c = t.1.val c) ∧
        ∀ c : C, k.val • v (t.1.val.symm c) = (t.2 c).val := by
    obtain ⟨k,hk,hπ⟩ := hperm t.1 t.1.property
    obtain ⟨l,hl,hw,hf⟩ := adjust_fibers S pr Finset.univ
      (fun c _ x y hx hy => by
        obtain ⟨g,hg,hxy,hz,hd⟩ := localMove c x y hx hy
        exact ⟨g,hg,hxy,hz,fun d _ => hd d⟩)
      (fun c => k • v (t.1.val.symm c)) (fun c => (t.2 c).val)
      (fun c _ => by rw [he,hv,hπ,t.1.val.apply_symm_apply]) (fun c _ => (t.2 c).property)
    exact ⟨⟨l*k,S.mul_mem hl hk⟩,fun c => by simp [mul_smul,hπ,hf],
      fun c => (mul_smul _ _ _).trans (hw c (Finset.mem_univ _))⟩
  have inj : Function.Injective (fun t => (hit t).choose) := by
    rintro ⟨p,u⟩ ⟨q,w⟩ heq
    have hu := (hit (p,u)).choose_spec
    have hw := (hit (q,w)).choose_spec
    change (hit (p,u)).choose = (hit (q,w)).choose at heq
    rw [heq] at hu
    have hp : p = q := Subtype.ext (Equiv.ext (fun c => (hu.1 c).symm.trans (hw.1 c)))
    subst q
    exact Prod.ext rfl (funext fun c => Subtype.ext ((hu.2 c).symm.trans (hw.2 c)))
  have hh := Nat.card_le_card_of_injective _ inj
  change Nat.card (P × ((c : C) → {x // pr x = c})) ≤ _ at hh
  simpa only [Nat.card_prod,Nat.card_pi,hb,Finset.prod_const,Finset.card_univ] using hh

end Critical.Gaetz

namespace Critical.Gaetz

variable {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]

abbrev Cosets (i : A →* B) := B ⧸ i.range

noncomputable def fixed (i : A →* B) (x : B) : ℕ :=
  Nat.card {q : Cosets i // x • q = q}

noncomputable def moved (i : A →* B) (x : B) : ℕ := Nat.card (Cosets i) - fixed i x

omit [Fintype A] [Fintype B] in
theorem fixed_mk_iff (i : A →* B) (x g : B) :
    x • (QuotientGroup.mk g : Cosets i) = QuotientGroup.mk g ↔ g⁻¹ * x * g ∈ i.range := by
  rw [eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq]
  simp [mul_assoc]

theorem induce_one (i : A →* B) (hi : Function.Injective i) (x : B) :
    induce i (fun _ => 1) x = (fixed i x : ℂ) := by
  classical
  let _ := Fintype.ofFinite (Cosets i)
  let e : B ≃ Cosets i × i.range := Subgroup.groupEquivQuotientProdSubgroup
  have he (g : B) : (e g).1 = QuotientGroup.mk g := rfl
  let f (q : Cosets i) : ℂ := if x • q = q then 1 else 0
  have h (g : B) : (∑ a : A, if g⁻¹ * x * g = i a then (1 : ℂ) else 0) = f (e g).1 := by
    rw [he]
    unfold f
    simp only [fixed_mk_iff]
    by_cases hm : g⁻¹ * x * g ∈ i.range
    · obtain ⟨a, ha⟩ := hm
      simp [← ha, hi.eq_iff]
    · have hne (a : A) : g⁻¹ * x * g ≠ i a := fun h => hm ⟨a, h.symm⟩
      simp [hne, hm]
  have hc : Fintype.card i.range = Fintype.card A := (Fintype.card_congr (MonoidHom.ofInjective hi).toEquiv).symm
  have hf : (∑ q : Cosets i, f q) = (fixed i x : ℂ) := by
    simp [f, fixed, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold induce
  simp_rw [h]
  rw [e.sum_comp (fun p : Cosets i × i.range => f p.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hf]
  rw [hc]
  field_simp

theorem fixed_one (i : A →* B) : fixed i 1 = Nat.card (Cosets i) := by
  classical
  simp [fixed]

omit [Fintype A] in
theorem fixed_le (i : A →* B) (x : B) : fixed i x ≤ Nat.card (Cosets i) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem card_mul_cosets (i : A →* B) (hi : Function.Injective i) :
    Nat.card (Cosets i) * Fintype.card A = Fintype.card B := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, ← Nat.card_prod]
  exact Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := i.range)).symm

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem first_index (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) :
    Nat.card (Cosets (i 0)) = r := by
  have h := ht.1 (fun _ => 1) (fun _ _ => rfl) 1
  rw [map_one, induce_one _ (hi 0), fixed_one, mul_one] at h
  exact_mod_cast h

theorem fixed_succ (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (n : ℕ) (x : G (n+1)) :
    fixed (i (n+1)) (i (n+1) x) = fixed (i n) x + r := by
  have h := ht.2 n (fun _ => 1) (fun _ _ => rfl) x
  change induce _ (fun _ => 1) _ - induce _ (fun _ => 1) _ = _ * 1 at h
  rw [induce_one _ (hi _), induce_one _ (hi _), mul_one] at h
  exact_mod_cast (show (_ : ℂ) = _ from (sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

theorem index_eq (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (n : ℕ) : Nat.card (Cosets (i n)) = r * (n+1) := by
  induction n with
  | zero => simpa using first_index hi ht
  | succ n ih =>
    have h := fixed_succ hi ht n 1
    simpa [map_one, fixed_one, ih, Nat.mul_succ] using h

theorem tower_order (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (n : ℕ) :
    Fintype.card (G n) = r ^ n * n.factorial := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [← card_mul_cosets _ (hi n), index_eq hi ht, ih, pow_succ, Nat.factorial_succ]
    ring

theorem moved_succ (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (n : ℕ) (x : G (n+1)) : moved (i (n+1)) (i (n+1) x) = moved (i n) x := by
  simp only [moved, index_eq hi ht, fixed_succ hi ht, Nat.mul_succ]
  omega

end Critical.Gaetz

namespace Critical.Gaetz

/-- Finite choices with a nearest-neighbor condition glue into a single sequence. -/
theorem glue_choices {X : ℕ → Type} [∀ n, Finite (X n)]
    (R : ∀ n, X n → X (n+1) → Prop)
    (h : ∀ m : ℕ, ∃ f : (n : Fin (m+1)) → X n,
      ∀ n : Fin m, R n (f n.castSucc) (f n.succ)) :
    ∃ f : (n : ℕ) → X n, ∀ n, R n (f n) (f (n+1)) := by
  let T (m : ℕ) := {f : (n : Fin (m+1)) → X n //
      ∀ n : Fin m, R n (f n.castSucc) (f n.succ)}
  have inst (n : ℕ) : Nonempty (T n) := by
    obtain ⟨f, hf⟩ := h n
    exact ⟨⟨f, hf⟩⟩
  let res {a b : ℕ} (hab : a ≤ b) (t : T b) : T a :=
    ⟨fun n => t.val ⟨n, by omega⟩, fun n => t.property ⟨n, by omega⟩⟩
  obtain ⟨p, hp⟩ := exists_seq_forall_proj_of_forall_finite (α := T) (@res)
    (by intros; rfl) (by intros; rfl) (fun _ _ => Set.toFinite _)
  let f (n : ℕ) : X n := (p n).val (Fin.last n)
  refine ⟨f, fun n => ?_⟩
  have he := congrArg (fun t : T n => t.val (Fin.last n)) (hp (Nat.le_succ n))
  change R n ((p n).val (Fin.last n)) _
  dsimp only at he
  rw [← he]
  exact (p (n+1)).property (Fin.last n)

/-- At arbitrarily large ranks the factorial term excludes components larger than r.
Only a cofinal set of ranks is needed to classify every finite initial segment. -/
theorem large_rank (r C L : ℕ) (hr : 0 < r) :
    ∃ N ≥ L, ∀ b t : ℕ, r ≤ b → b * t = r * N →
      r ^ N * N.factorial ≤ C ^ (r*N) * t.factorial → b = r := by
  let k := C ^ (r * (r+1)) + L + 1
  let N := (r+1)*k
  have hk : 0 < k := by dsimp [k]; omega
  have hN : L ≤ N := by dsimp [N]; rw [Nat.add_mul, one_mul]; dsimp [k]; omega
  refine ⟨N, hN, fun b t hb ht h => ?_⟩
  by_contra hne
  have hb' : r+1 ≤ b := by omega
  have ht' : t ≤ r*k := by
    apply Nat.le_of_mul_le_mul_left (c := r+1) _ (by omega)
    calc
      (r+1)*t ≤ b*t := Nat.mul_le_mul_right _ hb'
      _ = (r+1)*(r*k) := by rw [ht]; dsimp [N]; ring
  have hbase : C^(r*(r+1)) < r*k+1 := by
    have := Nat.le_mul_of_pos_left k hr
    dsimp [k] at *
    omega
  have hpow : C^(r*N) < (r*k+1)^k := by
    rw [show r*N = (r*(r+1))*k by dsimp [N]; ring, pow_mul]
    exact Nat.pow_lt_pow_left hbase hk.ne'
  have hu : C^(r*N)*t.factorial < N.factorial := calc
    _ ≤ C^(r*N)*(r*k).factorial := Nat.mul_le_mul_left _ (Nat.factorial_le ht')
    _ < (r*k+1)^k*(r*k).factorial := Nat.mul_lt_mul_of_pos_right hpow (Nat.factorial_pos _)
    _ ≤ N.factorial := by
      rw [mul_comm, show N = r*k+k by dsimp [N]; ring]
      exact Nat.factorial_mul_pow_le_factorial
  exact (not_le_of_gt hu) ((Nat.le_mul_of_pos_left _ (pow_pos hr _)).trans h)

end Critical.Gaetz

namespace Critical.Gaetz

open SimpleGraph

/-- An automorphism is determined by the permutation of components, the set of
images of one root per component, and the local images of incident edges. -/
theorem graph_bound {X : Type} [Fintype X] (S : SimpleGraph X) (D : ℕ)
    (hd : ∀ x, Nat.card (S.neighborSet x) ≤ D) :
    Nat.card (S ≃g S) ≤ (2 * (D+1)^D)^(Fintype.card X) *
      (Nat.card S.ConnectedComponent).factorial := by
  classical
  let _ := Fintype.ofFinite S.ConnectedComponent
  let _ (x : X) := Fintype.ofFinite (S.neighborSet x)
  let root (c : S.ConnectedComponent) := c.nonempty_supp.choose
  have hr (c) : S.connectedComponentMk (root c) = c := c.nonempty_supp.choose_spec
  let label (x : X) : S.neighborSet x ↪ Fin D := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hd x))
  let lab (x y : X) : Option (Fin D) := if h : S.Adj x y then some (label x ⟨y,h⟩) else none
  have lab_inj {x y z : X} (hy : S.Adj x y) (hz : S.Adj x z)
      (h : lab x y = lab x z) : y = z := by
    have he : (⟨y,hy⟩ : S.neighborSet x) = ⟨z,hz⟩ := by simpa [lab, hy, hz] using h
    exact congrArg Subtype.val he
  let roots (f : S ≃g S) := Set.range (fun c => f (root c))
  let localMap (f : S ≃g S) (x : X) (y : S.neighborSet x) := lab (f x) (f y.val)
  let code (f : S ≃g S) := (f.connectedComponentEquiv, roots f, localMap f)
  have hc : Function.Injective code := by
    intro f g h
    have hc := congrArg Prod.fst h
    have hs := congrArg (fun z => z.2.1) h
    have hl := congrArg (fun z => z.2.2) h
    change f.connectedComponentEquiv = g.connectedComponentEquiv at hc
    change roots f = roots g at hs
    change localMap f = localMap g at hl
    have hroot (c) : f (root c) = g (root c) := by
      have hin : f (root c) ∈ roots g := hs ▸ ⟨c, rfl⟩
      obtain ⟨d, he⟩ := hin
      have hcomp (a : S ≃g S) (k) :
          S.connectedComponentMk (a (root k)) = a.connectedComponentEquiv k := by
        conv_rhs => rw [← hr k]
        rfl
      have hdc := congrArg S.connectedComponentMk he
      rw [hcomp, hcomp, hc] at hdc
      simpa [g.connectedComponentEquiv.injective hdc] using he.symm
    have step {x y} (hxy : S.Adj x y) (he : f x = g x) : f y = g y := by
      have hval := congrFun (congrFun hl x) ⟨y, hxy⟩
      change lab (f x) (f y) = lab (g x) (g y) at hval
      rw [he] at hval
      exact lab_inj (he ▸ f.map_rel_iff.mpr hxy) (g.map_rel_iff.mpr hxy) hval
    ext x
    have hreach : S.Reachable (root (S.connectedComponentMk x)) x :=
      ConnectedComponent.exact (hr _)
    have path := (S.reachable_iff_reflTransGen _ _).mp hreach
    have prop {u v : X} (p : Relation.ReflTransGen S.Adj u v) (hu : f u = g u) : f v = g v := by
      induction p with
      | refl => exact hu
      | tail _ hy ih => exact step hy ih
    exact prop path (hroot _)
  have hcount := Nat.card_le_card_of_injective code hc
  change Nat.card (S ≃g S) ≤ Nat.card ((Equiv.Perm S.ConnectedComponent) ×
    (Set X) × ((x : X) → S.neighborSet x → Option (Fin D))) at hcount
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_set, Fintype.card_option, Fintype.card_fin] at hcount
  have hprod : (∏ x : X, (D+1)^Fintype.card (S.neighborSet x)) ≤ ((D+1)^D)^Fintype.card X := by
    calc
      _ ≤ ∏ _x : X, (D+1)^D := Finset.prod_le_prod' (fun x _ =>
        Nat.pow_le_pow_right (by omega) (by simpa [Nat.card_eq_fintype_card] using hd x))
      _ = _ := by simp
  rw [Nat.card_eq_fintype_card (α := S.ConnectedComponent), mul_pow]
  calc
    _ ≤ _ := hcount
    _ ≤ _ := by
      grw [hprod]
      exact le_of_eq (by ring)

end Critical.Gaetz

namespace Critical.Gaetz

variable {A B : Type} [Group A] [Group B] [Fintype B]

theorem fixed_pos_iff (i : A →* B) (x : B) :
    0 < fixed i x ↔ ∃ g : B, ∃ a : A, g⁻¹ * x * g = i a := by
  rw [fixed, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨q, hq⟩⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, ha⟩ := (fixed_mk_iff i x g).mp hq
      exact ⟨g, a, ha.symm⟩
  · rintro ⟨g, a, ha⟩
    exact ⟨⟨⟨QuotientGroup.mk g, (fixed_mk_iff i x g).mpr ⟨a, ha.symm⟩⟩⟩, inferInstance⟩

omit [Fintype B] in
theorem moved_conj (i : A →* B) (x g : B) : moved i (g⁻¹ * x * g) = moved i x := by
  unfold moved fixed
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (MulAction.toPerm g)
  intro q
  change (g⁻¹ * x * g) • q = q ↔ x • (g • q) = g • q
  simp [mul_smul, inv_smul_eq_iff]

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem first_fixed_eq_zero (h0 : Fintype.card (G 0) = 1) {x : G 1} (hx : x ≠ 1) :
    fixed (i 0) x = 0 := by
  by_contra! h
  obtain ⟨g, a, ha⟩ := (fixed_pos_iff (i 0) x).mp (Nat.pos_of_ne_zero h)
  obtain ⟨b, hb⟩ := Fintype.card_eq_one_iff.mp h0
  have : a = 1 := (hb a).trans (hb 1).symm
  apply hx
  simpa [this, mul_assoc] using congrArg (fun z => g * z * g⁻¹) ha

theorem moved_eq_zero_iff (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (n : ℕ) (x : G (n+1)) : moved (i n) x = 0 ↔ x = 1 := by
  refine ⟨?_, fun h => by simp [h, moved, fixed_one]⟩
  induction n with
  | zero =>
    intro h
    by_contra hx
    rw [moved, first_fixed_eq_zero h0 hx, Nat.sub_zero] at h
    exact (Nat.card_pos (α := Cosets (i 0))).ne' h
  | succ n ih =>
    intro h
    have hc := Nat.card_pos (α := Cosets (i (n+1)))
    have hp : 0 < fixed (i (n+1)) x := by unfold moved at h; omega
    obtain ⟨g, a, ha⟩ := (fixed_pos_iff _ _).mp hp
    have hh := moved_conj (i (n+1)) x g
    rw [ha, moved_succ hi ht, h] at hh
    simpa [ih a hh, mul_assoc] using congrArg (fun z => g * z * g⁻¹) ha

theorem coset_faithful (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (n : ℕ) :
    Function.Injective (MulAction.toPermHom (G (n+1)) (Cosets (i n))) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  apply (moved_eq_zero_iff h0 hi ht n x).mp
  have hall (q : Cosets (i n)) : x • q = q := Equiv.congr_fun hx q
  simp [moved, fixed, hall]

theorem rank_one_symmetric (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i 1) (n : ℕ) :
    Nonempty (G (n+1) ≃* Equiv.Perm (Fin (n+1))) := by
  classical
  let X := Cosets (i n)
  let _ : Fintype X := Fintype.ofFinite X
  have hx : Fintype.card X = n+1 := by simpa [X, Nat.card_eq_fintype_card] using index_eq hi ht n
  let e := (Fintype.equivFin X).trans (finCongr hx)
  let ρ := MulAction.toPermHom (G (n+1)) X
  have hρ : Function.Bijective ρ := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨coset_faithful h0 hi ht n, by simp [Fintype.card_perm, hx, tower_order h0 hi ht]⟩
  exact ⟨(MulEquiv.ofBijective ρ hρ).trans (Equiv.permCongrHom e)⟩

end Critical.Gaetz

namespace Critical.Gaetz

def extendPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun j => (p j).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun j => (p.symm j).castSucc)
  left_inv := Fin.lastCases (by simp) (fun j => by simp)
  right_inv := Fin.lastCases (by simp) (fun j => by simp)

def permIncl (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n+1)) where
  toFun := extendPerm
  map_one' := Equiv.ext (Fin.lastCases (by simp [extendPerm]) (fun j => by simp [extendPerm]))
  map_mul' p q := Equiv.ext (Fin.lastCases (by simp [extendPerm]) (fun j => by simp [extendPerm]))

def baseIncl (H : Type) [Group H] (n : ℕ) : (Fin n → H) →* (Fin (n+1) → H) where
  toFun f := Fin.lastCases 1 f
  map_one' := funext (Fin.lastCases (by simp) (fun j => by simp))
  map_mul' f g := funext (Fin.lastCases (by simp) (fun j => by simp))

def stdIncl (H : Type) [Group H] (n : ℕ) : Wreath H n →* Wreath H (n+1) :=
  SemidirectProduct.map (baseIncl H n) (permIncl n) (fun p => by
    ext f j
    change Fin.lastCases (motive := fun _ => H) 1 (fun k => f (p.symm k)) j = Fin.lastCases (motive := fun _ => H) 1 f (Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n) (fun k => (p.symm k).castSucc) j)
    exact Fin.lastCases (by simp) (fun k => by simp) j)

theorem stdIncl_injective (H : Type) [Group H] (n : ℕ) : Function.Injective (stdIncl H n) := by
  intro x y he
  apply SemidirectProduct.ext
  · funext j
    simpa [stdIncl, baseIncl] using congrArg (fun w => w.left j.castSucc) he
  · apply Equiv.ext
    intro j
    simpa [stdIncl, permIncl, extendPerm] using congrArg (fun w => w.right j.castSucc) he

theorem wreath_card (H : Type) [Group H] [Fintype H] (n : ℕ) :
    Nat.card (Wreath H n) = Fintype.card H ^ n * n.factorial := by
  rw [Nat.card_congr SemidirectProduct.equivProd]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

theorem glue_wreath {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (i : ∀ n, G n →* G (n+1))
    (h : ∀ m : ℕ, ∃ f : (n : Fin (m+1)) → G n ≃* Wreath (G 1) n,
      ∀ (n : Fin m) (x : G n), f n.succ (i n x) = stdIncl (G 1) n (f n.castSucc x)) :
    ∃ f : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, f (n+1) (i n x) = stdIncl (G 1) n (f n x) := by
  let inst (n : ℕ) : Finite (Wreath (G 1) n) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact glue_choices (X := fun n => G n ≃* Wreath (G 1) n)
    (fun n e f => ∀ x, f (i n x) = stdIncl (G 1) n (e x)) h

/-- Left translations on labelled blocks give the wreath product multiplication.
The cocycle is indexed by the destination block. -/
def wreathHom {H K : Type} [Group H] [Group K] {n : ℕ}
    (π : K →* Equiv.Perm (Fin n)) (c : K → Fin n → H)
    (hc1 : ∀ j, c 1 j = 1)
    (hcm : ∀ a b j, c (a*b) j = c a j * c b ((π a).symm j)) :
    K →* Wreath H n where
  toFun g := ⟨c g, π g⟩
  map_one' := SemidirectProduct.ext (funext hc1) π.map_one
  map_mul' a b := SemidirectProduct.ext (funext (hcm a b)) (π.map_mul a b)

theorem wreath_recognition {H K : Type} [Group H] [Group K] [Fintype H] [Fintype K] {n : ℕ}
    (F : K →* Wreath H n) (hf : Function.Injective F)
    (hc : Fintype.card K = Fintype.card H ^ n * n.factorial) : Nonempty (K ≃* Wreath H n) := by
  let _ : Finite (Wreath H n) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let _ := Fintype.ofFinite (Wreath H n)
  exact ⟨MulEquiv.ofBijective F ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hf, by rw [← Nat.card_eq_fintype_card (α := Wreath H n), wreath_card, hc]⟩)⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]

noncomputable def stabilizer_fiber (i : A →* B) (hi : Function.Injective i) (p : B → Prop)
    (hp : ∀ g x, p (g⁻¹ * x * g) ↔ p x) (q : Cosets i) :
    {a : A // p (i a)} ≃ {x : {x // p x} // x.val • q = q} := by
  classical
  apply Classical.choice
  induction q using QuotientGroup.induction_on with
  | H g =>
    let emb (a : {a : A // p (i a)}) : {x : {x // p x} // x.val • (QuotientGroup.mk g : Cosets i) = QuotientGroup.mk g} :=
      ⟨⟨g * i a * g⁻¹, (hp g _).mp (by simpa [mul_assoc] using a.property)⟩,
        (fixed_mk_iff _ _ _).mpr ⟨a, by simp [mul_assoc]⟩⟩
    apply Nonempty.intro
    apply Equiv.ofBijective emb
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hi
      have h := congrArg (fun z => z.val.val) hab
      simpa [emb] using h
    · rintro ⟨⟨x, hx⟩, hq⟩
      obtain ⟨a, ha⟩ := (fixed_mk_iff _ _ _).mp hq
      refine ⟨⟨a, ha.symm ▸ (hp g x).mpr hx⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      simp [emb, ha, mul_assoc]

omit [Fintype A] in
/-- Count a conjugation-stable set of elements fixing a point in two orders. -/
theorem count_fixed_pairs (i : A →* B) (hi : Function.Injective i) (p : B → Prop)
    (hp : ∀ g x, p (g⁻¹ * x * g) ↔ p x) (v : ℕ) (hv : ∀ x, p x → fixed i x = v) :
    Nat.card {x // p x} * v = Nat.card (Cosets i) * Nat.card {a // p (i a)} := by
  classical
  let _ := Fintype.ofFinite (Cosets i)
  let e := stabilizer_fiber i hi p hp
  let swap : (Σ x : {x // p x}, {q : Cosets i // x.val • q = q}) ≃
      (Σ q : Cosets i, {x : {x // p x} // x.val • q = q}) :=
    ⟨fun z => ⟨z.2.val, z.1, z.2.property⟩, fun z => ⟨z.2.val, z.1, z.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h := Nat.card_congr swap
  rw [Nat.card_sigma, Nat.card_sigma] at h
  change (∑ x : {x // p x}, fixed i x) = _ at h
  simpa only [fun x : {x // p x} => hv x x.property, fun q => (Nat.card_congr (e q)).symm,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] using h

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def firstMap (i : ∀ n, G n →* G (n+1)) : (n : ℕ) → G 1 →* G (n+1)
  | 0 => MonoidHom.id _
  | n+1 => (i (n+1)).comp (firstMap i n)

theorem first_moved_iff (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 0 < r) (x : G 1) : moved (i 0) x = r ↔ x ≠ 1 := by
  by_cases hx : x = 1
  · simp [hx, moved, fixed_one, hr.ne]
  · simp [hx, moved, first_fixed_eq_zero h0 hx, first_index hi ht]

theorem moved_iff_from_first (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 0 < r)
    (n : ℕ) (x : G (n+1)) :
    moved (i n) x = r ↔ ∃ a : G 1, a ≠ 1 ∧ IsConj (firstMap i n a) x := by
  induction n with
  | zero =>
    rw [first_moved_iff h0 hi ht hr]
    constructor
    · exact fun h => ⟨x, h, IsConj.refl _⟩
    · rintro ⟨a, ha, hc⟩ rfl
      obtain ⟨g, hg⟩ := isConj_iff.mp hc
      apply ha
      simpa [firstMap, mul_assoc] using congrArg (fun z => g⁻¹ * z * g) hg
  | succ n ih =>
    constructor
    · intro hx
      have hp : 0 < fixed (i (n+1)) x := by
        unfold moved at hx
        rw [index_eq hi ht, Nat.mul_succ] at hx
        by_contra! hq
        rw [Nat.eq_zero_of_le_zero hq, Nat.sub_zero] at hx
        have hpos : 0 < r*(n+1) := Nat.mul_pos hr (Nat.succ_pos n)
        omega
      obtain ⟨g, y, hy⟩ := (fixed_pos_iff _ _).mp hp
      have hm := moved_conj (i (n+1)) x g
      rw [hy, moved_succ hi ht, hx] at hm
      obtain ⟨a, ha, hconj⟩ := (ih y).mp hm
      obtain ⟨u, hu⟩ := isConj_iff.mp hconj
      have hc : IsConj (firstMap i (n+1) a) (i (n+1) y) := isConj_iff.mpr ⟨i (n+1) u, by simpa [firstMap] using congrArg (i (n+1)) hu⟩
      refine ⟨a, ha, hc.trans (isConj_iff.mpr ⟨g, ?_⟩)⟩
      simp [← hy, mul_assoc]
    · rintro ⟨a, ha, hc⟩
      obtain ⟨g, rfl⟩ := isConj_iff.mp hc
      have h := moved_conj (i (n+1)) (firstMap i (n+1) a) g⁻¹
      rw [inv_inv] at h
      rw [h]
      change moved _ (i (n+1) _) = _
      rw [moved_succ hi ht]
      exact (ih _).mpr ⟨a, ha, IsConj.refl _⟩

theorem count_minimal (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) :
    Nat.card {x : G (n+1) // moved (i n) x = r} = (n+1)*(r-1) := by
  classical
  induction n with
  | zero =>
    rw [Nat.card_congr (Equiv.subtypeEquivRight (first_moved_iff h0 hi ht hr)),
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, tower_order h0 hi ht]
    simp
  | succ n ih =>
    let p (x : G (n+2)) := moved (i (n+1)) x = r
    have hc := count_fixed_pairs (i (n+1)) (hi _) p
      (fun g x => by simp [p, moved_conj]) (r*(n+1)) (by
        intro x hx
        change Nat.card (Cosets (i (n+1))) - fixed (i (n+1)) x = r at hx
        rw [index_eq hi ht, Nat.mul_succ] at hx
        have hl := fixed_le (i (n+1)) x
        rw [index_eq hi ht, Nat.mul_succ] at hl
        omega)
    have hsub := Nat.card_congr (Equiv.subtypeEquivRight
      (show ∀ x : G (n+1), p (i (n+1) x) ↔ moved (i n) x = r by simp [p, moved_succ hi ht]))
    rw [index_eq hi ht, hsub, ih] at hc
    apply Nat.eq_of_mul_eq_mul_right (show 0 < r*(n+1) by positivity)
    exact hc.trans (by ring)

end Critical.Gaetz

namespace Critical.Gaetz

def StandardInitialSegments {G : ℕ → Type} [∀ n, Group (G n)]
    (i : ∀ n, G n →* G (n+1)) : Prop :=
  ∀ m : ℕ, ∃ f : (n : Fin (m+1)) → G n ≃* Wreath (G 1) n,
    ∀ (n : Fin m) (x : G n), f n.succ (i n x) = stdIncl (G 1) n (f n.castSucc x)

def HasYoungBranching {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (i : ∀ n, G n →* G (n+1)) : Prop :=
  ∃ (k : ℕ) (d : Fin k → ℕ) (f : ∀ n, IrreducibleCharacter (G n) ≃ DiagramsAt k n),
    (∀ j, 0 < d j) ∧ ∀ n χ ψ, branching (i n) χ ψ = diagramEdges d (f n χ) (f (n+1) ψ)

noncomputable abbrev wreathFintype (H : Type) [Group H] [Fintype H] (n : ℕ) :
    Fintype (Wreath H n) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def WreathBranching (H : Type) [Group H] [Fintype H] : Prop :=
  @HasYoungBranching (Wreath H) (fun _ => inferInstance) (wreathFintype H) (stdIncl H)

theorem assemble {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}
    (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (hseg : StandardInitialSegments i) (hw : WreathBranching (G 1)) :
    HasYoungBranching i ∧ Fintype.card (G 1) = r ∧ ∀ n, Nonempty (G n ≃* Wreath (G 1) n) := by
  let _ := wreathFintype (G 1)
  obtain ⟨e,he⟩ := glue_wreath i hseg
  obtain ⟨k,d,f,hd,hf⟩ := hw
  refine ⟨⟨k,d,fun n => (charEquiv (e n)).trans (f n),hd,?_⟩,
    by simpa using tower_order h0 hi ht 1, fun n => ⟨e n⟩⟩
  intro n χ ψ
  exact (branching_transport _ _ _ _ (he n) χ ψ).trans (hf _ _ _)

theorem wreath_when_one {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i 1) (n : ℕ) :
    Nonempty (G n ≃* Wreath (G 1) n) := by
  have hh : Fintype.card (G 1) = 1 := by simpa using tower_order h0 hi ht 1
  obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hh
  let _ : Subsingleton (G 1) := ⟨fun x y => (ha x).trans (ha y).symm⟩
  have e : Equiv.Perm (Fin n) ≃* Wreath (G 1) n := MulEquiv.ofBijective SemidirectProduct.inr
    ⟨fun x y h => congrArg SemidirectProduct.right h,
      fun g => ⟨g.right, SemidirectProduct.ext (Subsingleton.elim _ _) rfl⟩⟩
  cases n with
  | zero =>
    obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h0
    let _ : Subsingleton (G 0) := ⟨fun a b => (hx a).trans (hx b).symm⟩
    exact ⟨(MulEquiv.ofBijective (1 : G 0 →* Equiv.Perm (Fin 0))
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨1, Subsingleton.elim _ _⟩⟩).trans e⟩
  | succ n =>
    obtain ⟨f⟩ := rank_one_symmetric h0 hi ht n
    exact ⟨f.trans e⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {H X : Type} [Group H] {n : ℕ}

def coordinatePerm (w : Wreath H n) : Equiv.Perm (Fin n × H) where
  toFun x := (w.right x.1, w.left (w.right x.1) * x.2)
  invFun x := (w.right.symm x.1, (w.left x.1)⁻¹ * x.2)
  left_inv := by rintro ⟨j,a⟩; simp
  right_inv := by rintro ⟨j,a⟩; simp

def coordinateHom (H : Type) [Group H] (n : ℕ) : Wreath H n →* Equiv.Perm (Fin n × H) where
  toFun := coordinatePerm
  map_one' := Equiv.ext (fun x => by simp [coordinatePerm])
  map_mul' w v := by
    apply Equiv.ext
    rintro ⟨j,a⟩
    change (w.right (v.right j), (w.left _ * v.left (w.right.symm (w.right (v.right j)))) * a) =
      (w.right (v.right j), w.left _ * (v.left _ * a))
    simp [mul_assoc,coordinatePerm]

theorem coordinate_injective : Function.Injective (coordinateHom H n) := by
  intro u v h
  have hr : u.right = v.right := Equiv.ext (fun j => congrArg (fun p : Equiv.Perm (Fin n × H) => (p (j,1)).1) h)
  apply SemidirectProduct.ext _ hr
  funext j
  have h' := congrArg (fun p : Equiv.Perm (Fin n × H) => (p (u.right.symm j,1)).2) h
  simpa [coordinateHom,coordinatePerm,hr] using h'

noncomputable def chartHom (e : Fin n × H ↪ X) : Wreath H n →* Equiv.Perm X :=
  (Equiv.Perm.viaEmbeddingHom e).comp (coordinateHom H n)

theorem chart_injective (e : Fin n × H ↪ X) : Function.Injective (chartHom e) :=
  (Equiv.Perm.viaEmbeddingHom_injective e).comp coordinate_injective

theorem chart_apply (e : Fin n × H ↪ X) (w : Wreath H n) (j : Fin n) (a : H) :
    chartHom e w (e (j,a)) = e (w.right j,w.left (w.right j)*a) :=
  Equiv.Perm.viaEmbedding_apply _ _ _

theorem chart_outside (e : Fin n × H ↪ X) (w : Wreath H n) (x : X) (hx : x ∉ Set.range e) :
    chartHom e w x = x := Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx

theorem chart_extends (e : Fin n × H ↪ X) (E : Fin (n+1) × H ↪ X)
    (h : ∀ j a, E (j.castSucc,a) = e (j,a)) (w : Wreath H n) :
    chartHom E (stdIncl H n w) = chartHom e w := by
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ Set.range E
  · obtain ⟨⟨j,a⟩,rfl⟩ := hx
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have hnot : E (Fin.last n,a) ∉ Set.range e := by
        rintro ⟨⟨j,b⟩,hj⟩
        rw [← h] at hj
        exact Fin.castSucc_ne_last j (congrArg Prod.fst (E.injective hj))
      rw [chart_apply,chart_outside _ _ _ hnot]
      simp [stdIncl,permIncl,baseIncl,extendPerm]
    · rw [chart_apply,h k a,chart_apply]
      simp [stdIncl,permIncl,baseIncl,extendPerm,h]
  · have hh : x ∉ Set.range e := by rintro ⟨⟨j,a⟩,rfl⟩; exact hx ⟨(j.castSucc,a),h _ _⟩
    rw [chart_outside _ _ _ hx,chart_outside _ _ _ hh]

/-- An orbit of the required size forces the candidate subgroup to be all of K. -/
theorem fill_by_orbit {A K Y T : Type} [Group A] [Group K] [Fintype A] [Fintype K] [Fintype T]
    [MulAction K Y] (i : A →* K) (hi : Function.Injective i) (S : Subgroup K)
    (hsub : ∀ a, i a ∈ S) (y : Y) (hfix : ∀ a, i a • y = y)
    (label : T ↪ Y) (horb : ∀ t, ∃ s ∈ S, s • y = label t)
    (hc : Fintype.card K = Fintype.card T * Fintype.card A) : S = ⊤ := by
  classical
  choose s hs hsy using horb
  let F (z : T × A) : S := ⟨s z.1 * i z.2,S.mul_mem (hs _) (hsub _)⟩
  have hf : Function.Injective F := by
    rintro ⟨x,a⟩ ⟨z,b⟩ h
    have hh := congrArg (fun t : S => t.val • y) h
    have hx : x = z := label.injective (by simpa [F,mul_smul,hfix,hsy] using hh)
    subst z
    exact Prod.ext rfl (hi (by simpa [F] using congrArg Subtype.val h))
  apply Subgroup.eq_top_of_card_eq
  simp only [Nat.card_eq_fintype_card]
  exact le_antisymm (Fintype.card_subtype_le _)
    (by simpa only [hc,Fintype.card_prod] using Fintype.card_le_of_injective F hf)

theorem equal_ranges {K A B : Type} [Group K] [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* K) (g : B →* K) (hf : Function.Injective f) (hg : Function.Injective g)
    (hsub : f.range ≤ g.range) (hc : Nat.card A = Nat.card B) :
    ∃ e : A ≃* B, ∀ x, g (e x) = f x := by
  have hcard : Nat.card f.range = Nat.card g.range :=
    (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm.trans
      (hc.trans (Nat.card_congr (MonoidHom.ofInjective hg).toEquiv))
  let _ : Finite g.range := Finite.of_equiv B (MonoidHom.ofInjective hg).toEquiv
  have hr : f.range = g.range := Subgroup.eq_of_le_of_card_ge hsub hcard.ge
  let e := (MonoidHom.ofInjective hf).trans ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective hg).symm)
  exact ⟨e,fun x => MonoidHom.apply_ofInjective_symm hg _⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {A B : Type} [Group A] [Group B]

def suppGraph (i : A →* B) (r : ℕ) : SimpleGraph (Cosets i) where
  Adj q z := q ≠ z ∧ ∃ x : B, moved i x = r ∧ x • q ≠ q ∧ x • z ≠ z
  symm := by rintro q z ⟨hne, x, hx, hq, hz⟩; exact ⟨hne.symm, x, hx, hz, hq⟩
  loopless := fun _ h => h.1 rfl

theorem smul_adj (i : A →* B) (r : ℕ) (g : B) {q z : Cosets i}
    (h : (suppGraph i r).Adj q z) : (suppGraph i r).Adj (g • q) (g • z) := by
  obtain ⟨hne, x, hx, hq, hz⟩ := h
  refine ⟨fun he => hne (MulAction.injective g he), g*x*g⁻¹, ?_, ?_, ?_⟩
  · simpa using (moved_conj i x g⁻¹).trans hx
  · simpa [mul_smul] using hq
  · simpa [mul_smul] using hz

def graphPerm (i : A →* B) (r : ℕ) (g : B) : suppGraph i r ≃g suppGraph i r where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro q z
    constructor
    · intro h
      simpa using smul_adj i r g⁻¹ h
    · exact smul_adj i r g

variable [Fintype B]

theorem card_support (i : A →* B) (x : B) : Nat.card {q : Cosets i // x • q ≠ q} = moved i x := by
  classical
  let _ := Fintype.ofFinite (Cosets i)
  simp only [moved, fixed, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

theorem graph_degree (i : A →* B) (r m : ℕ) (q : Cosets i)
    (h : Nat.card {x : {x : B // moved i x = r} // x.val • q ≠ q} = m) :
    Nat.card ((suppGraph i r).neighborSet q) ≤ m*r := by
  classical
  let E := {x : {x : B // moved i x = r} // x.val • q ≠ q}
  let pairs := Σ x : E, {z : Cosets i // x.val.val • z ≠ z}
  have hw (z : (suppGraph i r).neighborSet q) : ∃ t : pairs, t.2.val = z.val := by
    obtain ⟨_, x, hx, hq, hz⟩ := z.property
    exact ⟨⟨⟨⟨x,hx⟩,hq⟩,⟨z,hz⟩⟩, rfl⟩
  have inj : Function.Injective (fun z => (hw z).choose) := by
    intro z w he
    exact Subtype.ext ((hw z).choose_spec.symm.trans ((congrArg (fun t : pairs => t.2.val) he).trans (hw w).choose_spec))
  apply (Nat.card_le_card_of_injective _ inj).trans_eq
  change Nat.card (Σ x : E, {z : Cosets i // x.val.val • z ≠ z}) = _
  rw [Nat.card_sigma]
  simpa only [card_support, fun x : E => x.val.property, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] using congrArg (· * r) h

theorem component_large (i : A →* B) (r : ℕ) (q : Cosets i)
    (x : B) (hx : moved i x = r) (hq : x • q ≠ q) :
    r ≤ Nat.card (((suppGraph i r).connectedComponentMk q).supp) := by
  apply ((card_support i x).trans hx).ge.trans
  let f (z : {z : Cosets i // x • z ≠ z}) :
      ((suppGraph i r).connectedComponentMk q).supp :=
    ⟨z.val, by
      by_cases he : z.val = q
      · simp [he]
      · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (show (suppGraph i r).Adj z.val q from ⟨he, x, hx, z.property, hq⟩)⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : ((suppGraph i r).connectedComponentMk q).supp => z.val) h))

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem movers_through (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 0 < r)
    (n : ℕ) (q : Cosets (i (n+1))) :
    Nat.card {x : {x : G (n+2) // moved (i (n+1)) x = r} // x.val • q ≠ q} = r-1 := by
  classical
  let p (x : G (n+2)) := moved (i (n+1)) x = r
  let e := stabilizer_fiber (i (n+1)) (hi _) p (fun g x => by simp [p, moved_conj]) q
  have hsub := Nat.card_congr (Equiv.subtypeEquivRight
    (show ∀ x : G (n+1), p (i (n+1) x) ↔ moved (i n) x = r by simp [p, moved_succ hi ht]))
  have hfix := (Nat.card_congr e).symm.trans (hsub.trans (count_minimal h0 hi ht hr n))
  change Nat.card {x : {x : G (n+2) // p x} // ¬ x.val • q = q} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, hfix]
  change Nat.card {x : G (n+2) // moved (i (n+1)) x = r} - _ = _
  rw [count_minimal h0 hi ht hr, Nat.succ_mul, Nat.add_sub_cancel_left]

theorem high_components (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r) (L : ℕ) :
    ∃ n : ℕ, L ≤ n+2 ∧ ∀ c : (suppGraph (i (n+1)) r).ConnectedComponent,
      Nat.card c.supp = r := by
  classical
  let D := (r-1)*r
  let C := 2 * (D+1)^D
  obtain ⟨N, hN, hlarge⟩ := large_rank r C (L+2) (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, N = n+2 := ⟨N-2, by omega⟩
  let S := suppGraph (i (n+1)) r
  let X := Cosets (i (n+1))
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype S.ConnectedComponent := Fintype.ofFinite _
  let q : X := QuotientGroup.mk 1
  let c₀ := S.connectedComponentMk q
  let b := Nat.card c₀.supp
  let t := Nat.card S.ConnectedComponent
  have hb (c : S.ConnectedComponent) : Nat.card c.supp = b := by
    obtain ⟨v,hv⟩ := c.nonempty_supp
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (G (n+2)) q v
    let f := graphPerm (i (n+1)) r g
    have hc : f.connectedComponentEquiv c₀ = c := by
      change S.connectedComponentMk (g • q) = c
      rwa [hg]
    rw [← hc]
    exact (Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp f c₀)).symm
  have hcard : Fintype.card X = r*(n+2) := by
    rw [← Nat.card_eq_fintype_card]
    exact index_eq hi ht _
  have hbt : b*t = r*(n+2) := by
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv S.connectedComponentMk)
    rw [Nat.card_sigma] at h
    change (∑ c : S.ConnectedComponent, Nat.card c.supp) = Nat.card X at h
    simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h
    simpa [t, Nat.card_eq_fintype_card, hcard, mul_comm] using h
  have hl : r ≤ b := by
    have hm := movers_through h0 hi ht (by omega) n q
    have hpos : 0 < Nat.card {x : {x : G (n+2) // moved (i (n+1)) x = r} // x.val • q ≠ q} := by omega
    obtain ⟨⟨⟨x,hx⟩,hp⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact component_large _ r q x hx hp
  have hg := graph_bound S D (fun x => graph_degree _ r _ x (movers_through h0 hi ht (by omega) n x))
  have hi' : Function.Injective (graphPerm (i (n+1)) r) := by
    intro x y he
    exact coset_faithful h0 hi ht (n+1) (congrArg (fun f => f.toEquiv) he)
  let _ : Finite (S ≃g S) := Finite.of_injective (fun f : S ≃g S => (f : X → X)) DFunLike.coe_injective
  have hc := (Nat.card_le_card_of_injective _ hi').trans hg
  rw [Nat.card_eq_fintype_card (α := G (n+2)), tower_order h0 hi ht, hcard] at hc
  exact ⟨n, by omega, fun c => (hb c).trans (hlarge b t hl hbt hc)⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {H : Type} [Group H] {n : ℕ}

def lastSwap (H : Type) [Group H] {n : ℕ} (b : Fin n) : Wreath H (n+1) :=
  ⟨1,Equiv.swap b.castSucc (Fin.last n)⟩

/-- Adjoining the swap of a new block with an old one generates the next wreath group. -/
theorem generate_next [Fintype H] (b : Fin n) (S : Subgroup (Wreath H (n+1)))
    (hi : ∀ w, stdIncl H n w ∈ S) (hs : lastSwap H b ∈ S) : S = ⊤ := by
  classical
  let _ := Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := wreathAction H n)).symm
  let _ := Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := wreathAction H (n+1))).symm
  let _ : MulAction (Wreath H (n+1)) (Fin (n+1) × H) := MulAction.compHom _ (coordinateHom H (n+1))
  let y : Fin (n+1) × H := (Fin.last n,1)
  have old (j : Fin n) (a : H) : ∃ w ∈ S, w • y = (j.castSucc,a) := by
    let l : Wreath H n := ⟨fun _ => a, Equiv.swap b j⟩
    refine ⟨stdIncl H n l * lastSwap H b, S.mul_mem (hi _) hs, ?_⟩
    rw [mul_smul]
    change coordinatePerm (stdIncl H n l) (coordinatePerm (lastSwap H b) y) = _
    simp [coordinatePerm,y,stdIncl,permIncl,baseIncl,extendPerm,l,lastSwap]
  refine fill_by_orbit (stdIncl H n) (stdIncl_injective H n) S hi y
    (fun w => ?_) (Function.Embedding.refl _) ?_ ?_
  · change coordinatePerm (stdIncl H n w) y = y
    simp [coordinatePerm,y,stdIncl,permIncl,baseIncl,extendPerm]
  · rintro ⟨j,a⟩
    change ∃ w ∈ S, w • y = (j,a)
    refine Fin.lastCases ?_ (fun k => old k a) j
    obtain ⟨w,hw,hy⟩ := old b a
    refine ⟨lastSwap H b * w,S.mul_mem hs hw,?_⟩
    rw [mul_smul,hy]
    change coordinatePerm (lastSwap H b) (b.castSucc,a) = _
    simp [coordinatePerm,lastSwap]
  · rw [← Nat.card_eq_fintype_card (α := Wreath H (n+1)),← Nat.card_eq_fintype_card (α := Wreath H n),
      wreath_card,wreath_card]
    simp [Fintype.card_prod,Nat.factorial_succ,pow_succ]
    ring

theorem chart_step {X K : Type} [Group K] [Fintype H] (ρ : K →* Equiv.Perm X)
    (e : Fin n × H ↪ X) (E : Fin (n+1) × H ↪ X) (b : Fin n)
    (h : ∀ j a, E (j.castSucc,a) = e (j,a))
    (hold : (chartHom e).range ≤ ρ.range) (hs : chartHom E (lastSwap H b) ∈ ρ.range) :
    (chartHom E).range ≤ ρ.range := by
  let S := ρ.range.comap (chartHom E)
  have ht : S = ⊤ := generate_next b S (fun w => by
    change chartHom E (stdIncl H n w) ∈ ρ.range
    rw [chart_extends e E h]
    exact hold ⟨w,rfl⟩) hs
  rintro _ ⟨w,rfl⟩
  change w ∈ S
  rw [ht]
  trivial

end Critical.Gaetz

namespace Critical.Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def embed (i : ∀ n, G n →* G (n+1)) {m n : ℕ} (h : m ≤ n) : G m →* G n :=
  Nat.leRecOn h (@fun k f => (i k).comp f) (MonoidHom.id _)

omit [∀ n, Fintype (G n)] in
theorem embed_injective (hi : ∀ n, Function.Injective (i n)) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (embed i h) := by
  induction h with
  | refl => simp [embed, Nat.leRecOn_self, Function.Injective]
  | step h ih => simpa [embed, Nat.leRecOn_succ h] using (hi _).comp ih

theorem embed_moved (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    {m n : ℕ} (h : m ≤ n) (x : G (m+1)) :
    moved (i n) (embed i (Nat.succ_le_succ h) x) = moved (i m) x := by
  induction h with
  | refl => simp [embed, Nat.leRecOn_self]
  | step h ih =>
    rw [embed, Nat.leRecOn_succ (Nat.succ_le_succ h), MonoidHom.comp_apply, moved_succ hi ht]
    exact ih

variable {A B : Type} [Group A] [Group B] [Fintype B]

theorem support_is_component (j : A →* B) (r : ℕ) (hr : 0 < r)
    (hb : ∀ c : (suppGraph j r).ConnectedComponent, Nat.card c.supp = r)
    (x : B) (hx : moved j x = r) :
    ∃ c : (suppGraph j r).ConnectedComponent, ∀ q : Cosets j, x • q ≠ q ↔ q ∈ c.supp := by
  let U := {q : Cosets j | x • q ≠ q}
  have hu : Nat.card U = r := (card_support j x).trans hx
  obtain ⟨⟨q,hq⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card U by omega)).1
  let c := (suppGraph j r).connectedComponentMk q
  have hsub : U ⊆ c.supp := by
    intro z hz
    by_cases h : z = q
    · subst z; exact rfl
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (suppGraph j r).Adj z q from ⟨h, x, hx, hz, hq⟩)
  have he : U = c.supp := Set.eq_of_subset_of_ncard_le hsub (by
    change Nat.card c.supp ≤ Nat.card U
    rw [hb, hu])
  exact ⟨c, fun z => Set.ext_iff.mp he z⟩

/-- All movers in a subgroup with single-component supports must share a component. -/
theorem common_component {K X : Type} [Group K] [MulAction K X] (S : SimpleGraph X)
    (k₀ : K) (hk₀ : k₀ ≠ 1)
    (h : ∀ k : K, k ≠ 1 → ∃ c : S.ConnectedComponent, ∀ x : X, k • x ≠ x ↔ x ∈ c.supp) :
    ∃ c : S.ConnectedComponent, ∀ k : K, k ≠ 1 → ∀ x : X, k • x ≠ x ↔ x ∈ c.supp := by
  obtain ⟨c,hc⟩ := h k₀ hk₀
  refine ⟨c, fun k hk => ?_⟩
  obtain ⟨d,hd⟩ := h k hk
  by_cases he : c = d
  · exact he ▸ hd
  obtain ⟨x,hx⟩ := c.nonempty_supp
  obtain ⟨y,hy⟩ := d.nonempty_supp
  have hxd : x ∉ d.supp := fun hh => he (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx hh)
  have hyc : y ∉ c.supp := fun hh => he (SimpleGraph.ConnectedComponent.eq_of_common_vertex hh hy)
  have hfix : k • x = x := not_not.mp (fun hh => hxd ((hd x).mp hh))
  have hfix' : k₀ • y = y := not_not.mp (fun hh => hyc ((hc y).mp hh))
  have hm : (k₀*k) • x ≠ x := by simpa [mul_smul, hfix] using (hc x).mpr hx
  have hm' : (k₀*k) • y ≠ y := by
    intro hh
    exact (hd y).mpr hy (MulAction.injective k₀ ((mul_smul k₀ k y).symm.trans (hh.trans hfix'.symm)))
  have hne : k₀*k ≠ 1 := fun hh => hm (by rw [hh, one_smul])
  obtain ⟨e,he'⟩ := h _ hne
  exact False.elim (he ((SimpleGraph.ConnectedComponent.eq_of_common_vertex hx ((he' x).mp hm)).trans
    (SimpleGraph.ConnectedComponent.eq_of_common_vertex ((he' y).mp hm') hy)))

theorem first_block {n : ℕ} (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r)
    (hb : ∀ c : (suppGraph (i n) r).ConnectedComponent, Nat.card c.supp = r) :
    ∃ c : (suppGraph (i n) r).ConnectedComponent,
      ∀ a : G 1, a ≠ 1 → ∀ q : Cosets (i n),
        (embed i (Nat.succ_le_succ (Nat.zero_le n)) a) • q ≠ q ↔ q ∈ c.supp := by
  let f := embed i (Nat.succ_le_succ (Nat.zero_le n))
  let _ : MulAction (G 1) (Cosets (i n)) := MulAction.compHom _ f
  have hcard : 1 < Fintype.card (G 1) := by simpa [tower_order h0 hi ht] using (show 1 < r by omega)
  have hn := Fintype.exists_ne_of_one_lt_card hcard (1 : G 1)
  obtain ⟨a,ha⟩ := hn
  apply common_component (K := G 1) _ a ha
  intro k hk
  apply support_is_component _ _ (by omega) hb (f k)
  exact (embed_moved hi ht (Nat.zero_le n) k).trans ((first_moved_iff h0 hi ht (by omega) k).mpr hk)

end Critical.Gaetz

namespace Critical.Gaetz

structure BlockChart (H X C : Type) (pr : X → C) (n : ℕ) (I : Set C) where
  names : Fin n ≃ I
  coords : Fin n × H ↪ X
  block : ∀ j a, pr (coords (j,a)) = (names j).val
  covers : ∀ x, pr x ∈ I → x ∈ Set.range coords

variable {H X C : Type} [Group H] {n : ℕ} {pr : X → C} {I J : Set C}

theorem extend_chart [DecidableEq C] (old : BlockChart H X C pr n I) (b : Fin n) (d : C)
    (hd : d ∉ I) (hJ : J = insert d I) (u : Equiv.Perm X)
    (hinv : ∀ x, u (u x) = x)
    (hu : ∀ x, pr (u x) = Equiv.swap (old.names b).val d (pr x))
    (hoff : ∀ x, pr x ≠ (old.names b).val → pr x ≠ d → u x = x) :
    ∃ E : BlockChart H X C pr (n+1) J,
      (∀ j a, E.coords (j.castSucc,a) = old.coords (j,a)) ∧ chartHom E.coords (lastSwap H b) = u := by
  classical
  let name (j : Fin (n+1)) : C := Fin.lastCases d (fun k => (old.names k).val) j
  have name_old (j : Fin n) : name j.castSucc = (old.names j).val := by simp [name]
  have name_last : name (Fin.last n) = d := by simp [name]
  have nm_inj : Function.Injective name := by
    intro x y
    refine Fin.lastCases ?_ (fun j => ?_) x <;> refine Fin.lastCases ?_ (fun k => ?_) y
    · exact fun _ => rfl
    · intro h
      rw [name_last,name_old] at h
      exact False.elim (hd (h ▸ (old.names _).property))
    · intro h
      rw [name_last,name_old] at h
      exact False.elim (hd (h ▸ (old.names _).property))
    · intro h
      exact congrArg Fin.castSucc (old.names.injective (Subtype.ext (by simpa only [name_old] using h)))
  have nr : Set.range name = J := by
    rw [hJ]
    ext c
    constructor
    · rintro ⟨j,rfl⟩
      exact Fin.lastCases (by simp [name]) (fun k => by simp [name,(old.names k).property]) j
    · rintro (rfl | hc)
      · exact ⟨Fin.last n,name_last⟩
      · obtain ⟨k,hk⟩ := old.names.surjective ⟨c,hc⟩
        exact ⟨k.castSucc,(name_old _).trans (congrArg Subtype.val hk)⟩
  let names := (Equiv.ofInjective name nm_inj).trans (Equiv.setCongr nr)
  let F (z : Fin (n+1) × H) : X := Fin.lastCases (u (old.coords (b,z.2))) (fun j => old.coords (j,z.2)) z.1
  have f_old (j : Fin n) (a : H) : F (j.castSucc,a) = old.coords (j,a) := by simp [F]
  have f_new (a : H) : F (Fin.last n,a) = u (old.coords (b,a)) := by simp [F]
  have block (j : Fin (n+1)) (a : H) : pr (F (j,a)) = name j :=
    Fin.lastCases (by rw [f_new,hu,old.block,Equiv.swap_apply_left,name_last])
      (fun k => by rw [f_old,old.block,name_old]) j
  have fi : Function.Injective F := by
    rintro ⟨j,a⟩ ⟨k,t⟩ h
    obtain rfl : j = k := nm_inj ((block j a).symm.trans ((congrArg pr h).trans (block k t)))
    apply congrArg (Prod.mk j)
    revert h
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro hh
      rw [f_new,f_new] at hh
      exact congrArg Prod.snd (old.coords.injective (u.injective hh))
    · intro hh
      rw [f_old,f_old] at hh
      exact congrArg Prod.snd (old.coords.injective hh)
  have covers (x : X) (hx : pr x ∈ J) : x ∈ Set.range F := by
    rcases (hJ ▸ hx) with he | hi
    · have hux : pr (u x) = (old.names b).val := by rw [hu,he,Equiv.swap_apply_right]
      obtain ⟨⟨j,a⟩,hj⟩ := old.covers (u x) (hux ▸ (old.names b).property)
      obtain rfl : j = b := old.names.injective (Subtype.ext ((old.block j a).symm.trans ((congrArg pr hj).trans hux)))
      exact ⟨(Fin.last n,a),(f_new _).trans ((congrArg u hj).trans (hinv x))⟩
    · obtain ⟨⟨j,a⟩,hj⟩ := old.covers _ hi
      exact ⟨(j.castSucc,a),(f_old _ _).trans hj⟩
  let E : BlockChart H X C pr (n+1) J := ⟨names,⟨F,fi⟩,block,covers⟩
  refine ⟨E,f_old,Equiv.ext (fun x => ?_)⟩
  by_cases hx : x ∈ Set.range E.coords
  · obtain ⟨⟨j,a⟩,rfl⟩ := hx
    rw [chart_apply]
    change F (Equiv.swap b.castSucc (Fin.last n) j,1*a) = u (F (j,a))
    rw [one_mul]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Equiv.swap_apply_right,f_old,f_new,hinv]
    · by_cases he : k = b
      · subst k; rw [Equiv.swap_apply_left,f_new,f_old]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using he) (Fin.castSucc_ne_last _),f_old,hoff]
        · rw [old.block]; exact fun h => he (old.names.injective (Subtype.ext h))
        · rw [old.block]; exact fun h => hd (h ▸ (old.names k).property)
  · have hn : pr x ∉ J := fun h => hx (covers _ h)
    rw [chart_outside _ _ _ hx,hoff]
    · intro he; exact hn (hJ ▸ Set.mem_insert_of_mem _ (he ▸ (old.names b).property))
    · intro he; exact hn (hJ ▸ (he ▸ Set.mem_insert _ _))

end Critical.Gaetz

namespace Critical.Gaetz

variable {H K X C : Type} [Group H] [Group K] [Fintype H] [Fintype K] [Finite C]
  [MulAction K X] [MulAction K C]

/-- Count the orbit of a distinguished block from conjugates of its regular subgroup.
The upper bound counts movers through a single point in the ambient tower. -/
theorem orbit_count (f : H →* K) (hf : Function.Injective f) (p : K → Prop)
    (hp : ∀ g, p g ↔ ∃ a : H, a ≠ 1 ∧ IsConj (f a) g)
    (pr : X → C) (hs : Function.Surjective pr) (he : ∀ (g : K) (x : X), pr (g • x) = g • pr x)
    (c₀ : C) (home : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ pr x = c₀)
    (bound : ∀ x : X, Nat.card {g : {g // p g} // g.val • x ≠ x} ≤ Fintype.card H - 1) :
    Nat.card {g // p g} = Nat.card (MulAction.orbit K c₀) * (Fintype.card H - 1) := by
  classical
  let O := MulAction.orbit K c₀
  let E := {g : K // p g}
  have conj_moves (a : H) (ha : a ≠ 1) (u : K) (x : X) :
      (u * f a * u⁻¹) • x ≠ x ↔ pr x = u • c₀ := by
    have hh := home a ha (u⁻¹ • x)
    rw [he, inv_smul_eq_iff] at hh
    simpa [mul_smul, smul_eq_iff_eq_inv_smul] using hh
  have witnesses (g : E) : ∃ c : O, ∀ x : X, g.val • x ≠ x ↔ pr x = c.val := by
    obtain ⟨a,ha,hc⟩ := (hp g.val).mp g.property
    obtain ⟨u,hu⟩ := isConj_iff.mp hc
    exact ⟨⟨u • c₀, ⟨u,rfl⟩⟩, fun x => hu ▸ conj_moves a ha u x⟩
  let blk (g : E) := (witnesses g).choose
  have spec (g : E) (x : X) : g.val • x ≠ x ↔ pr x = (blk g).val := (witnesses g).choose_spec x
  have fibers (c : O) : Nat.card {g : E // blk g = c} = Fintype.card H - 1 := by
    obtain ⟨x,hx⟩ := hs c.val
    let into (z : {g : E // blk g = c}) : {g : E // g.val • x ≠ x} :=
      ⟨z.val, (spec _ _).mpr (hx.trans (congrArg Subtype.val z.property).symm)⟩
    have hupper := (Nat.card_le_card_of_injective into
      (fun a b he => Subtype.ext (congrArg (fun z : {g : E // g.val • x ≠ x} => z.val) he))).trans (bound x)
    apply le_antisymm hupper
    obtain ⟨u,hu⟩ := c.property
    let inj (a : {a : H // a ≠ 1}) : {g : E // blk g = c} := by
      let g : E := ⟨u*f a*u⁻¹, (hp _).mpr ⟨a,a.property,isConj_iff.mpr ⟨u,rfl⟩⟩⟩
      have hm : g.val • x ≠ x := (conj_moves a a.property u x).mpr (hx.trans hu.symm)
      exact ⟨g, Subtype.ext (((spec _ _).mp hm).symm.trans hx)⟩
    have hinj : Function.Injective inj := by
      intro a b hab
      apply Subtype.ext
      apply hf
      simpa [inj] using congrArg (fun z => z.val.val) hab
    simpa only [Nat.card_eq_fintype_card (α := {a : H // a ≠ 1}), Fintype.card_subtype_compl,
      Fintype.card_subtype_eq] using Nat.card_le_card_of_injective inj hinj
  let _ := Fintype.ofFinite O
  have h := (Nat.card_congr (Equiv.sigmaFiberEquiv blk)).symm
  rw [Nat.card_sigma] at h
  simpa only [fibers, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    ← Nat.card_eq_fintype_card] using h

omit [Fintype K] [Finite C] [MulAction K C] in
/-- A free action on a block of the same size as the group is regular. -/
theorem block_regular (f : H →* K) (pr : X → C) (c : C)
    (home : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ pr x = c)
    (hb : Nat.card {x : X // pr x = c} = Fintype.card H) [Finite X]
    (x₀ : X) (hx : pr x₀ = c) : ∀ y, pr y = c → ∃! a : H, f a • x₀ = y := by
  classical
  let F (a : H) : {x : X // pr x = c} := ⟨f a • x₀, by
    by_cases ha : a = 1
    · simpa [ha] using hx
    · apply (home a ha _).mp
      exact fun he => (home a ha x₀).mpr hx (MulAction.injective (f a) he)⟩
  have inj : Function.Injective F := by
    intro a b h
    by_contra hn
    have hne : b⁻¹*a ≠ 1 := by intro he; exact hn ((inv_mul_eq_one.mp he).symm)
    apply (home _ hne _).mpr hx
    have he := congrArg Subtype.val h
    change f a • x₀ = f b • x₀ at he
    simp [map_mul, mul_smul, he]
  let _ := Fintype.ofFinite {x : X // pr x = c}
  have hbij := (Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj, by simpa only [Nat.card_eq_fintype_card] using hb.symm⟩
  intro y hy
  obtain ⟨a,ha⟩ := hbij.surjective ⟨y,hy⟩
  exact ⟨a, congrArg Subtype.val ha, fun b h => inj ((Subtype.ext h).trans ha.symm)⟩

end Critical.Gaetz

namespace Critical.Gaetz

variable {H K X C : Type} [Group H] [Group K] [Fintype H] [Finite X]
  [MulAction K X]

theorem first_chart (f : H →* K) (pr : X → C) (c : C) (I : Set C) (hI : I = {c})
    (x₀ : X) (hx : pr x₀ = c) (hb : Nat.card {x : X // pr x = c} = Fintype.card H)
    (home : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ pr x = c) :
    ∃ E : BlockChart H X C pr 1 I, (chartHom E.coords).range ≤ ((MulAction.toPermHom K X).comp f).range := by
  classical
  subst I
  let names : Fin 1 ≃ ({c} : Set C) := Equiv.ofBijective (fun _ => ⟨c,Set.mem_singleton _⟩)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨0,Subsingleton.elim _ _⟩⟩
  let F (z : Fin 1 × H) : X := f z.2 • x₀
  have hblock (a : H) : pr (f a • x₀) = c := by
    by_cases h : a = 1
    · simpa [h] using hx
    apply (home a h _).mp
    exact (MulAction.injective _).ne ((home _ h _).mpr hx)
  have reg := block_regular f pr c home hb x₀ hx
  have hinj : Function.Injective F := by
    intro x y he
    apply Prod.ext (Subsingleton.elim _ _)
    obtain ⟨a,_,unique⟩ := reg (F y) (hblock y.2)
    exact (unique x.2 he).trans (unique y.2 rfl).symm
  let E : BlockChart H X C pr 1 {c} := ⟨names,⟨F,hinj⟩,fun j a => hblock a,by
    intro x hi
    obtain ⟨a,ha,_⟩ := reg x hi
    exact ⟨(0,a),ha⟩⟩
  refine ⟨E,?_⟩
  rintro _ ⟨w,rfl⟩
  refine ⟨w.left 0,Equiv.ext (fun x => ?_)⟩
  change f (w.left 0) • x = chartHom E.coords w x
  by_cases hh : x ∈ Set.range E.coords
  · obtain ⟨⟨j,a⟩,rfl⟩ := hh
    rw [chart_apply]
    change f (w.left 0) • (f a • x₀) = f (w.left (w.right j)*a) • x₀
    rw [Subsingleton.elim (w.right j) 0,map_mul,mul_smul]
  · rw [chart_outside _ _ _ hh]
    by_cases h : w.left 0 = 1
    · simp [h]
    · exact not_not.mp (fun hne => hh (E.covers _ ((home _ h _).mp hne)))

end Critical.Gaetz

namespace Critical.Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

omit [∀ n, Fintype (G n)] in
theorem embed_first {m n : ℕ} (h : m ≤ n) (a : G 1) :
    embed i (Nat.succ_le_succ h) (firstMap i m a) = firstMap i n a := by
  induction h with
  | refl => simp [embed, Nat.leRecOn_self]
  | step h ih =>
    rw [embed, Nat.leRecOn_succ (Nat.succ_le_succ h), MonoidHom.comp_apply]
    exact congrArg (i _) ih

omit [∀ n, Fintype (G n)] in
theorem firstMap_injective (hi : ∀ n, Function.Injective (i n)) (n : ℕ) :
    Function.Injective (firstMap i n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact (hi _).comp ih

def onBlocks {A B : Type} [Group A] [Group B] (j : A →* B) (r : ℕ) :
    B →* Equiv.Perm (suppGraph j r).ConnectedComponent where
  toFun g := (graphPerm j r g).connectedComponentEquiv
  map_one' := by
    apply Equiv.ext
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact congrArg (suppGraph j r).connectedComponentMk (one_smul B v)
  map_mul' g h := by
    apply Equiv.ext
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact congrArg (suppGraph j r).connectedComponentMk (mul_smul g h v)

def blockOrbit {m N : ℕ} (i : ∀ n, G n →* G (n+1)) (h : m ≤ N) (r : ℕ)
    (c : (suppGraph (i N) r).ConnectedComponent) :=
  Set.range (fun g : G (m+1) => onBlocks (i N) r (embed i (Nat.succ_le_succ h) g) c)

theorem tower_orbit_count (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 2 ≤ r) {m n : ℕ} (hm : m ≤ n+1)
    (c : (suppGraph (i (n+1)) r).ConnectedComponent)
    (hc : ∀ a : G 1, a ≠ 1 → ∀ q : Cosets (i (n+1)), firstMap i (n+1) a • q ≠ q ↔ q ∈ c.supp) :
    Nat.card (blockOrbit i hm r c) = m+1 := by
  classical
  let S := suppGraph (i (n+1)) r
  let j := embed i (Nat.succ_le_succ hm)
  let _ : MulAction (G (m+1)) (Cosets (i (n+1))) := MulAction.compHom _ j
  let _ : MulAction (G (m+1)) S.ConnectedComponent :=
    MulAction.compHom _ ((onBlocks (i (n+1)) r).comp j)
  let p (g : G (m+1)) := moved (i m) g = r
  have hh (a : G 1) (ha : a ≠ 1) (x : Cosets (i (n+1))) :
      firstMap i m a • x ≠ x ↔ S.connectedComponentMk x = c := by
    change (embed i (Nat.succ_le_succ hm) (firstMap i m a)) • x ≠ x ↔ _
    rw [embed_first hm]
    exact hc a ha x
  have upper (x : Cosets (i (n+1))) :
      Nat.card {g : {g // p g} // g.val • x ≠ x} ≤ Fintype.card (G 1) - 1 := by
    let F (z : {g : {g // p g} // g.val • x ≠ x}) :
        {y : {y : G (n+2) // moved (i (n+1)) y = r} // y.val • x ≠ x} :=
      ⟨⟨j z.val.val, (embed_moved hi ht hm _).trans z.val.property⟩, z.property⟩
    have hj : Function.Injective F := by
      intro a b he
      apply Subtype.ext
      apply Subtype.ext
      exact embed_injective hi _ (congrArg (fun z => z.val.val) he)
    have h := Nat.card_le_card_of_injective F hj
    rw [movers_through h0 hi ht (by omega)] at h
    simpa [tower_order h0 hi ht] using h
  have h := orbit_count (firstMap i m) (firstMap_injective hi m) p
    (moved_iff_from_first h0 hi ht (by omega) m) S.connectedComponentMk
    (fun c => c.exists_rep) (fun _ _ => rfl) c hh upper
  change Nat.card {g : G (m+1) // moved (i m) g = r} =
    Nat.card (blockOrbit i hm r c) * (Fintype.card (G 1) - 1) at h
  rw [count_minimal h0 hi ht (by omega), tower_order h0 hi ht] at h
  simp only [pow_one, Nat.factorial_one, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r-1) h.symm

end Critical.Gaetz

namespace Critical.Gaetz

variable {C : Type} [Finite C]

/-- Every permutation preserving the orbit can be realized on that orbit. -/
def FullOn (K : Subgroup (Equiv.Perm C)) (S : Set C) : Prop :=
  ∀ p : Equiv.Perm C, (∀ x, p x ∈ S ↔ x ∈ S) → ∃ k ∈ K, ∀ x ∈ S, k x = p x

omit [Finite C] in
theorem extend_full {K L : Subgroup (Equiv.Perm C)} (hKL : K ≤ L)
    (S T : Set C) (y : C) (hy : y ∉ S) (hT : T = insert y S)
    (hK : ∀ k ∈ K, ∀ x, k x ∈ S ↔ x ∈ S)
    (hL : ∀ k ∈ L, ∀ x, k x ∈ T ↔ x ∈ T)
    (htrans : ∀ z ∈ T, ∃ l ∈ L, l y = z) (ih : FullOn K S) : FullOn L T := by
  intro p hp
  have hyT : y ∈ T := hT ▸ Set.mem_insert _ _
  obtain ⟨l,hl,hly⟩ := htrans (p y) ((hp y).mpr hyT)
  let a := l⁻¹ * p
  have hay : a y = y := by change l.symm (p y) = y; rw [← hly, l.symm_apply_apply]
  have hdiff (x : C) : x ∈ S ↔ x ∈ T ∧ x ≠ y := by
    rw [hT, Set.mem_insert_iff]; aesop
  have ha (x : C) : a x ∈ S ↔ x ∈ S := by
    rw [hdiff, hdiff x]
    have hne : a x ≠ y ↔ x ≠ y := by rw [← hay, a.injective.ne_iff, hay]
    exact and_congr ((hL _ (L.inv_mem hl) (p x)).trans (hp x)) hne
  obtain ⟨k,hk,hka⟩ := ih a ha
  have hky : k y = y := by
    have := (hL _ (hKL hk) y).mpr hyT
    have := (hK _ hk y).not.mpr hy
    rw [hT, Set.mem_insert_iff] at *
    tauto
  refine ⟨l*k,L.mul_mem hl (hKL hk),fun x hx => ?_⟩
  rcases hT ▸ hx with he | hs
  · simpa [he,hky] using hly
  · change l (k x) = p x
    rw [hka x hs]
    exact l.apply_symm_apply _

theorem one_more {S T : Set C} (h : S ⊆ T) (hc : T.ncard = S.ncard + 1) :
    ∃ y ∉ S, T = insert y S := by
  classical
  have hcard : (T \ S).ncard = 1 := by rw [Set.ncard_diff h, hc]; omega
  obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp hcard
  have H := Set.diff_union_of_subset h
  rw [hy, Set.singleton_union] at H
  exact ⟨y,(show y ∈ T \ S by simp [hy]).2,H.symm⟩

omit [Finite C] in
theorem range_orbit_mem (K : Subgroup (Equiv.Perm C)) (c : C) (k : Equiv.Perm C) (hk : k ∈ K) (x : C) :
    k x ∈ MulAction.orbit K c ↔ x ∈ MulAction.orbit K c := by
  change (⟨k,hk⟩ : K) • x ∈ MulAction.orbit K c ↔ _
  simp only [← MulAction.orbit_eq_iff, MulAction.orbit_smul]

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def blockHom (i : ∀ n, G n →* G (n+1)) {m N : ℕ} (h : m ≤ N) (r : ℕ) :=
  (onBlocks (i N) r).comp (embed i (Nat.succ_le_succ h))

omit [∀ n, Fintype (G n)] in
theorem blockHom_next {m N : ℕ} (h : m+1 ≤ N) :
    (blockHom i h r).comp (i (m+1)) = blockHom i (Nat.le_of_succ_le h) r := by
  ext x : 1
  change onBlocks _ _ (embed i _ (i _ x)) = onBlocks _ _ (embed i _ x)
  congr 1
  have aux {a b : ℕ} (hab : a+1 ≤ b) (x : G a) :
      embed i hab (i a x) = embed i ((Nat.le_succ a).trans hab) x := by
    induction hab with
    | refl => simp [embed, Nat.leRecOn_self, Nat.leRecOn_succ']
    | step h ih =>
      rw [embed, Nat.leRecOn_succ h, MonoidHom.comp_apply, embed, Nat.leRecOn_succ ((Nat.le_succ _).trans h)]
      exact congrArg (i _) ih
  exact aux (Nat.succ_le_succ h) x

omit [∀ n, Fintype (G n)] in
theorem orbit_range_eq {m N : ℕ} (h : m ≤ N) (c : (suppGraph (i N) r).ConnectedComponent) :
    blockOrbit i h r c = MulAction.orbit (blockHom i h r).range c := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨_,⟨g,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨_,g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩

theorem tower_full_on {N : ℕ} (c : (suppGraph (i N) r).ConnectedComponent)
    (cards : ∀ m (h : m ≤ N), Nat.card (blockOrbit i h r c) = m+1)
    (m : ℕ) (h : m ≤ N) :
    FullOn (blockHom i h r).range (blockOrbit i h r c) := by
  classical
  induction m with
  | zero =>
    have hc : (blockOrbit i h r c).ncard = 1 := cards _ _
    obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp hc
    rw [hy]
    intro p hp
    refine ⟨1,one_mem _,fun x hx => ?_⟩
    have hpy := (hp y).mpr (Set.mem_singleton y)
    simpa [Set.mem_singleton_iff.mp hx] using hpy.symm
  | succ m ih =>
    let h' := Nat.le_of_succ_le h
    let K := (blockHom i h' r).range
    let L := (blockHom i h r).range
    let S := blockOrbit i h' r c
    let T := blockOrbit i h r c
    have hKL : K ≤ L := by
      rintro _ ⟨g,rfl⟩
      exact ⟨i _ g, DFunLike.congr_fun (blockHom_next (i := i) (r := r) h) g⟩
    have hs : S = MulAction.orbit K c := orbit_range_eq _ _
    have ht : T = MulAction.orbit L c := orbit_range_eq _ _
    have hin : S ⊆ T := by
      rw [hs,ht]
      rintro _ ⟨k,rfl⟩
      exact ⟨⟨k.val,hKL k.property⟩,rfl⟩
    have hcard : T.ncard = S.ncard+1 := by
      change Nat.card (blockOrbit i h r c) = Nat.card (blockOrbit i h' r c) + 1
      rw [cards, cards]
    obtain ⟨y,hy,hins⟩ := one_more hin hcard
    apply extend_full hKL S T y hy hins
    · rw [hs]; exact range_orbit_mem _ _
    · rw [ht]; exact range_orbit_mem _ _
    · intro z hz
      have hyT : y ∈ T := hins ▸ Set.mem_insert _ _
      rw [ht] at hz hyT
      obtain ⟨a,ha⟩ := hyT
      obtain ⟨b,hb⟩ := hz
      exact ⟨(b*a⁻¹).val,(b*a⁻¹).property, by
        change (b*a⁻¹) • y = z
        rw [← ha, mul_smul, inv_smul_smul]
        exact hb⟩
    · exact ih h'

end Critical.Gaetz

namespace Critical.Gaetz

variable {X C K : Type} [Group K] [MulAction K X] [MulAction K C]

def SupportedSwap (pr : X → C) (k : K) (c d : C) : Prop :=
  k • c = d ∧ k • d = c ∧ ∀ x, pr x ≠ c → pr x ≠ d → k • x = x

theorem swap_support_budget [Finite X] (pr : X → C) (he : ∀ (k : K) x, pr (k • x) = k • pr x)
    {c d : C} (hcd : c ≠ d) (r : ℕ)
    (hc : Nat.card {x : X // pr x = c} = r) (hd : Nat.card {x : X // pr x = d} = r)
    (k : K) (h1 : k • c = d) (h2 : k • d = c) (hb : Nat.card {x : X // k • x ≠ x} ≤ 2*r) :
    SupportedSwap pr k c d := by
  let U := {x : X | pr x = c}
  let V := {x : X | pr x = d}
  let M := {x : X | k • x ≠ x}
  have dis : Disjoint U V := Set.disjoint_left.mpr (fun x hx hy => hcd (hx.symm.trans hy))
  have sub : U ∪ V ⊆ M := by
    intro x h hx
    have hh := he k x
    rw [hx] at hh
    rcases h with hu | hv
    · change pr x = c at hu
      exact hcd (by simpa [hu,h1] using hh)
    · change pr x = d at hv
      exact hcd.symm (by simpa [hv,h2] using hh)
  have heq : U ∪ V = M := Set.eq_of_subset_of_ncard_le sub (by
    rw [Set.ncard_union_eq dis]
    change Nat.card {x : X // k • x ≠ x} ≤ Nat.card {x : X // pr x = c} + Nat.card {x : X // pr x = d}
    rw [hc,hd]; omega)
  refine ⟨h1,h2,fun x hxc hxd => ?_⟩
  by_contra hm
  have hh : x ∈ U ∪ V := heq ▸ hm
  exact hh.elim hxc hxd

theorem conj_supported {pr : X → C} (he : ∀ (k : K) x, pr (k • x) = k • pr x)
    {k : K} {c d : C} (h : SupportedSwap pr k c d) (u : K) :
    SupportedSwap pr (u*k*u⁻¹) (u • c) (u • d) := by
  refine ⟨by simp [mul_smul,h.1], by simp [mul_smul,h.2.1], fun x hxc hxd => ?_⟩
  have hh := h.2.2 (u⁻¹ • x)
  rw [he] at hh
  simp only [mul_smul]
  rw [hh (fun e => hxc (inv_smul_eq_iff.mp e)) (fun e => hxd (inv_smul_eq_iff.mp e)), smul_inv_smul]

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem top_swap_support (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    {N : ℕ} (hN : 1 ≤ N)
    (cards : ∀ c : (suppGraph (i N) r).ConnectedComponent, Nat.card c.supp = r)
    {c d : (suppGraph (i N) r).ConnectedComponent} (hcd : c ≠ d) (u : G 2)
    (h1 : onBlocks (i N) r (embed i (Nat.succ_le_succ hN) u) c = d)
    (h2 : onBlocks (i N) r (embed i (Nat.succ_le_succ hN) u) d = c) :
    ∀ x : Cosets (i N), (suppGraph (i N) r).connectedComponentMk x ≠ c →
      (suppGraph (i N) r).connectedComponentMk x ≠ d → embed i (Nat.succ_le_succ hN) u • x = x := by
  let _ := MulAction.compHom (suppGraph (i N) r).ConnectedComponent (onBlocks (i N) r)
  apply (swap_support_budget (suppGraph (i N) r).connectedComponentMk (fun _ _ => rfl)
    hcd r (cards c) (cards d) _ h1 h2 ?_).2.2
  rw [card_support, embed_moved hi ht hN]
  unfold moved
  rw [index_eq hi ht]
  omega

end Critical.Gaetz

namespace Critical.Gaetz

variable {C : Type}

theorem swap_preserves [DecidableEq C] {S : Set C} {a b : C} (ha : a ∈ S) (hb : b ∈ S)
    (x : C) : Equiv.swap a b x ∈ S ↔ x ∈ S := by
  by_cases h : x = a
  · simp [h,ha,hb]
  by_cases h' : x = b
  · simp [h',ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem move_two {S : Set C} {a b c d : C} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Equiv.Perm C, (∀ x, p x ∈ S ↔ x ∈ S) ∧ p a = c ∧ p b = d := by
  classical
  let l := Equiv.swap a c
  have hp (x : C) : l x ∈ S ↔ x ∈ S := swap_preserves ha hc x
  have hla : l a = c := Equiv.swap_apply_left a c
  have hne : c ≠ l b := hla ▸ l.injective.ne hab
  exact ⟨Equiv.swap (l b) d * l,fun x => (swap_preserves ((hp b).mpr hb) hd _).trans (hp x),
    by simp [Equiv.Perm.mul_apply,hla,Equiv.swap_apply_of_ne_of_ne hne hcd],Equiv.swap_apply_left _ _⟩

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

omit [∀ n, Fintype (G n)] in
theorem embed_comp {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (g : G a) :
      embed i hbN (embed i hab g) = embed i (hab.trans hbN) g := by
  induction hbN with
  | refl => simp [embed, Nat.leRecOn_self]
  | step hh ih =>
      simp only [embed, Nat.leRecOn_succ hh, Nat.leRecOn_succ (hab.trans hh), MonoidHom.comp_apply]
      exact congrArg (i _) ih

omit [∀ n, Fintype (G n)] in
theorem blockHom_comp_between {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    (blockHom i hbN r).comp (embed i (Nat.succ_le_succ hab)) = blockHom i (hab.trans hbN) r := by
  induction hab with
  | refl => ext g : 1; simp [embed, Nat.leRecOn_self]
  | step h ih =>
    ext g : 1
    rw [MonoidHom.comp_apply, embed, Nat.leRecOn_succ (Nat.succ_le_succ h), MonoidHom.comp_apply]
    exact (DFunLike.congr_fun (blockHom_next (i := i) (r := r) hbN) _).trans
      (DFunLike.congr_fun (ih (Nat.le_of_succ_le hbN)) g)

omit [∀ n, Fintype (G n)] in
theorem orbit_mono {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (c : (suppGraph (i N) r).ConnectedComponent) :
    blockOrbit i (hab.trans hbN) r c ⊆ blockOrbit i hbN r c := by
  rintro z ⟨g,rfl⟩
  exact ⟨embed i (Nat.succ_le_succ hab) g,
    Equiv.congr_fun (DFunLike.congr_fun (blockHom_comp_between (i := i) (r := r) hab hbN) g) c⟩

/-- At every rank above the first, any two active blocks admit a lift fixing
the complement pointwise in the common top-rank action. -/
theorem lifts_all_pairs (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N)
    (hc : ∀ c : (suppGraph (i N) r).ConnectedComponent, Nat.card c.supp = r)
    (c₀ : (suppGraph (i N) r).ConnectedComponent)
    (cards : ∀ a (ha : a ≤ N), Nat.card (blockOrbit i ha r c₀) = a+1)
    {c d : (suppGraph (i N) r).ConnectedComponent}
    (hcin : c ∈ blockOrbit i h r c₀) (hdin : d ∈ blockOrbit i h r c₀) (hcd : c ≠ d) :
    ∃ g : G (m+1), blockHom i h r g c = d ∧ blockHom i h r g d = c ∧
      ∀ x : Cosets (i N), (suppGraph (i N) r).connectedComponentMk x ≠ c →
        (suppGraph (i N) r).connectedComponentMk x ≠ d → embed i (Nat.succ_le_succ h) g • x = x := by
  classical
  let S := suppGraph (i N) r
  let I := blockOrbit i h r c₀
  let J := blockOrbit i (hm.trans h) r c₀
  have hJ : J.ncard = 2 := cards 1 _
  obtain ⟨a,b,hab,he⟩ := Set.ncard_eq_two.mp hJ
  have ha : a ∈ J := he ▸ Set.mem_insert _ _
  have hb : b ∈ J := he ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := tower_full_on c₀ cards 1 (hm.trans h) (Equiv.swap a b) (swap_preserves ha hb)
  have hu1 : blockHom i (hm.trans h) r u a = b := (hu a ha).trans (Equiv.swap_apply_left _ _)
  have hu2 : blockHom i (hm.trans h) r u b = a := (hu b hb).trans (Equiv.swap_apply_right _ _)
  let _ := MulAction.compHom S.ConnectedComponent (onBlocks (i N) r)
  have hs : SupportedSwap S.connectedComponentMk (embed i (Nat.succ_le_succ (hm.trans h)) u) a b :=
    ⟨hu1,hu2,top_swap_support hi ht (hm.trans h) hc hab u hu1 hu2⟩
  have sub : J ⊆ I := orbit_mono hm h c₀
  obtain ⟨p,hp,hpa,hpb⟩ := move_two (sub ha) (sub hb) hcin hdin hab hcd
  obtain ⟨_,⟨t,rfl⟩,ht'⟩ := tower_full_on c₀ cards m h p hp
  let j := embed i (Nat.succ_le_succ h)
  let v := embed i (Nat.succ_le_succ hm) u
  have hja : (j t) • a = c := (ht' a (sub ha)).trans hpa
  have hjb : (j t) • b = d := (ht' b (sub hb)).trans hpb
  have hsv := conj_supported (pr := S.connectedComponentMk) (fun _ _ => rfl) hs (j t)
  rw [hja,hjb] at hsv
  have hh : j (t*v*t⁻¹) = j t * embed i (Nat.succ_le_succ (hm.trans h)) u * (j t)⁻¹ := by
    simp only [map_mul,map_inv,j,v,embed_comp]
  refine ⟨t*v*t⁻¹,?_⟩
  change SupportedSwap S.connectedComponentMk (j _) c d
  rwa [hh]

end Critical.Gaetz

namespace Critical.Gaetz

variable {H K X C : Type} [Group H] [Group K] [Fintype H] [Fintype K]
  [MulAction K X] [MulAction K C]

/-- At the second rank the two disjoint copies of the first group occupy
the entire block kernel. A supported interchange can therefore be corrected
on one side to have square acting trivially. -/
theorem straighten_swap (pr : X → C) (he : ∀ (k : K) x, pr (k • x) = k • pr x)
    (f : H →* K) {c d : C} (hcd : c ≠ d) (x₀ : X) (hx : pr x₀ = c)
    (home : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ pr x = c)
    (hf : ∀ a : H, ∀ b : C, f a • b = b)
    (u : K) (hu : SupportedSwap pr u c d) (hsize : Fintype.card K = 2 * Fintype.card H ^ 2) :
    ∃ k : K, SupportedSwap pr k c d ∧ ∀ x : X, k • (k • x) = x := by
  classical
  have off (a : H) (x : X) (h : pr x ≠ c) : f a • x = x := by
    by_cases h1 : a = 1
    · simp [h1]
    exact not_not.mp (fun h2 => h ((home a h1 x).mp h2))
  have free : Function.Injective (fun a : H => f a • x₀) := by
    intro a b hab
    by_contra hn
    have hne : b⁻¹*a ≠ 1 := fun h => hn (inv_mul_eq_one.mp h).symm
    apply (home _ hne _).mpr hx
    simp [map_mul,mul_smul,hab]
  let g (b : H) := u * f b * u⁻¹
  have gc (b : H) (z : C) : g b • z = z := by simp [g,mul_smul,hf]
  have gon (b : H) (x : X) (h : pr x ≠ d) : g b • x = x := by
    have hh : pr (u⁻¹ • x) ≠ c := by rw [he]; exact fun e => h ((inv_smul_eq_iff.mp e).trans hu.1)
    simp [g,mul_smul,off b _ hh]
  let v (a b : H) := f a * g b
  have vc (a b : H) (z : C) : v a b • z = z := by simp [v,mul_smul,hf,gc]
  have v1 (a b : H) : v a b • x₀ = f a • x₀ := by simp [v,mul_smul,gon b x₀ (hx ▸ hcd)]
  have v2 (a b : H) : v a b • (u • x₀) = u • (f b • x₀) := by
    have hh : pr (u • (f b • x₀)) ≠ c := by simp [he,hx,hf,hu.1,hcd.symm]
    simp [v,g,mul_smul,off a _ hh]
  have vinj {a b a' b' : H} (h : v a b = v a' b') : a = a' ∧ b = b' := by
    exact ⟨free (by simpa only [v1] using congrArg (fun z : K => z • x₀) h),
      free (MulAction.injective u (by simpa only [v2] using congrArg (fun z : K => z • (u • x₀)) h))⟩
  let code (t : Bool × H × H) : K := (if t.1 then u else 1) * v t.2.1 t.2.2
  have sep (a b a' b' : H) : v a b ≠ u*v a' b' := by
    intro hh
    exact hcd (by simpa only [mul_smul,vc,hu.1] using congrArg (fun k : K => k • c) hh)
  have hinj : Function.Injective code := by
    rintro ⟨s,a,b⟩ ⟨t,a',b'⟩ h
    cases s <;> cases t <;> simp only [code, Bool.false_eq_true, if_false, if_true, one_mul,
      mul_right_inj] at h
    · obtain ⟨rfl,rfl⟩ := vinj h; rfl
    · exact False.elim (sep _ _ _ _ h)
    · exact False.elim (sep _ _ _ _ h.symm)
    · obtain ⟨rfl,rfl⟩ := vinj h; rfl
  have surj := ((Fintype.bijective_iff_injective_and_card code).mpr
    ⟨hinj,by simp [Fintype.card_prod,hsize,pow_two]⟩).surjective
  obtain ⟨⟨t,a,b⟩,hab⟩ := surj (u*u)
  have hv : v a b = u*u := by
    cases t
    · simpa [code] using hab
    · have h := congrArg (fun k : K => k • c) hab
      simp only [code,if_true,mul_smul,vc,hu.1,hu.2.1] at h
      exact False.elim (hcd h.symm)
  have square (z : X) (hz : pr z = c) : u • (u • z) = f a • z := by
    rw [← mul_smul,← hv]
    simp [v,mul_smul,gon b z (hz ▸ hcd)]
  let k := u * f a⁻¹
  have kc : k • c = d := by simp only [k,mul_smul,hf,hu.1]
  have kd : k • d = c := by simp only [k,mul_smul,hf,hu.2.1]
  have ko (z : X) (hc : pr z ≠ c) (hd : pr z ≠ d) : k • z = z := by
    exact (mul_smul u (f a⁻¹) z).trans (by rw [off _ _ hc,hu.2.2 _ hc hd])
  have sqc (z : X) (hz : pr z = c) : k • (k • z) = z := by
    have h1 : pr (f a⁻¹ • z) = c := by rw [he,hf,hz]
    have h2 : pr (u • (f a⁻¹ • z)) ≠ c := by rw [he,h1,hu.1]; exact hcd.symm
    simp only [k,mul_smul]
    rw [off _ _ h2,square _ h1,map_inv,smul_inv_smul]
  refine ⟨k,⟨kc,kd,ko⟩,fun z => ?_⟩
  by_cases hc : pr z = c
  · exact sqc z hc
  by_cases hd : pr z = d
  · exact MulAction.injective k (sqc (k • z) (by rw [he,hd,kd]))
  · rw [ko z hc hd,ko z hc hd]

end Critical.Gaetz

namespace Critical.Gaetz

theorem finite_path {N : ℕ} (X : Fin (N+1) → Type)
    (R : ∀ j : Fin N, X j.castSucc → X j.succ → Prop)
    (x₀ : X 0) (next : ∀ j x, ∃ y, R j x y) :
    ∃ f : (j : Fin (N+1)) → X j, ∀ j, R j (f j.castSucc) (f j.succ) := by
  classical
  let f : ∀ j, X j := Fin.induction (motive := X) x₀ (fun j x => (next j x).choose)
  exact ⟨f,fun j => by simpa [f,Fin.induction_succ] using (next j (f j.castSucc)).choose_spec⟩

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def ambientHom (i : ∀ n, G n →* G (n+1)) {m N : ℕ} (h : m ≤ N+1) :=
  (MulAction.toPermHom (G (N+1)) (Cosets (i N))).comp (embed i h)

theorem ambient_dimension (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) {m N : ℕ} (h : m ≤ N+1)
    (E : Fin m × G 1 ↪ Cosets (i N)) (hin : (chartHom E).range ≤ (ambientHom i h).range) :
    ∃ e : G m ≃* Wreath (G 1) m, ∀ x, chartHom E (e x) = ambientHom i h x := by
  let _ := wreathFintype (G 1) m
  have hh : Nat.card (Wreath (G 1) m) = Nat.card (G m) := by
    rw [wreath_card,Nat.card_eq_fintype_card (α := G m),tower_order h0 hi ht,tower_order h0 hi ht]
    simp
  obtain ⟨e,he⟩ := equal_ranges (chartHom E) (ambientHom i h) (chart_injective E)
    ((coset_faithful h0 hi ht N).comp (embed_injective hi h)) hin hh
  exact ⟨e.symm,fun x => (he (e.symm x)).symm.trans (congrArg (ambientHom i h) (e.apply_symm_apply x))⟩

omit [∀ n, Fintype (G n)] in
theorem ambient_next {m N : ℕ} (h : m+1 ≤ N+1) (x : G m) :
    ambientHom i h (i m x) = ambientHom i ((Nat.le_succ m).trans h) x := by
  apply congrArg (MulAction.toPermHom (G (N+1)) (Cosets (i N)))
  have hh := embed_comp (i := i) (Nat.le_succ m) h x
  simpa only [embed,Nat.leRecOn_succ',MonoidHom.comp_apply,MonoidHom.id_apply] using hh

end Critical.Gaetz

namespace Critical.Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

omit [∀ n, Fintype (G n)] in
theorem in_blockOrbit {a N : ℕ} (h : a ≤ N) (c : (suppGraph (i N) r).ConnectedComponent) :
    c ∈ blockOrbit i h r c := by
  refine ⟨1,?_⟩
  change blockHom i h r 1 c = c
  simp

theorem pure_lifts (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N)
    (hc : ∀ c : (suppGraph (i N) r).ConnectedComponent, Nat.card c.supp = r)
    (c₀ : (suppGraph (i N) r).ConnectedComponent)
    (home : ∀ a : G 1, a ≠ 1 → ∀ x : Cosets (i N), firstMap i N a • x ≠ x ↔ x ∈ c₀.supp)
    (cards : ∀ a (ha : a ≤ N), Nat.card (blockOrbit i ha r c₀) = a+1)
    {c d : (suppGraph (i N) r).ConnectedComponent}
    (hcin : c ∈ blockOrbit i h r c₀) (hdin : d ∈ blockOrbit i h r c₀) (hcd : c ≠ d) :
    ∃ g : G (m+1), g*g = 1 ∧ blockHom i h r g c = d ∧ blockHom i h r g d = c ∧
      ∀ x : Cosets (i N), (suppGraph (i N) r).connectedComponentMk x ≠ c →
        (suppGraph (i N) r).connectedComponentMk x ≠ d → embed i (Nat.succ_le_succ h) g • x = x := by
  classical
  let S := suppGraph (i N) r
  let j := embed i (Nat.succ_le_succ (hm.trans h))
  let J := blockOrbit i (hm.trans h) r c₀
  have ha : c₀ ∈ J := in_blockOrbit _ _
  have hJ : J.ncard = 2 := cards 1 _
  obtain ⟨b,hb,hbne⟩ : ∃ b ∈ J, b ≠ c₀ := by
    by_contra! hh
    have eq : J = {c₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨ha,hh⟩
    simp [eq] at hJ
  obtain ⟨u,huc,hub,huoff⟩ := lifts_all_pairs hi ht (by decide : 1 ≤ 1) (hm.trans h)
    hc c₀ cards ha hb hbne.symm
  let _ : MulAction (G 2) (Cosets (i N)) := MulAction.compHom _ j
  let _ : MulAction (G 2) S.ConnectedComponent := MulAction.compHom _ (blockHom i (hm.trans h) r)
  have he (k : G 2) (x : Cosets (i N)) : S.connectedComponentMk (k • x) = k • S.connectedComponentMk x := rfl
  have hf (a : G 1) (ha : a ≠ 1) (x : Cosets (i N)) :
      firstMap i 1 a • x ≠ x ↔ S.connectedComponentMk x = c₀ := by
    change embed i (Nat.succ_le_succ (hm.trans h)) (firstMap i 1 a) • x ≠ x ↔ _
    rw [embed_first (hm.trans h)]
    exact home _ ha _
  have hall (a : G 1) (z : S.ConnectedComponent) : firstMap i 1 a • z = z := by
    obtain ⟨x,hx⟩ := z.exists_rep
    change S.connectedComponentMk x = z at hx
    rw [← hx,← he]
    by_cases hfix : firstMap i 1 a • x = x
    · rw [hfix]
    have hne : a ≠ 1 := fun hh => hfix (by simp [hh])
    have hmove : firstMap i 1 a • (firstMap i 1 a • x) ≠ firstMap i 1 a • x :=
      (MulAction.injective _).ne hfix
    exact ((hf _ hne _).mp hmove).trans ((hf _ hne _).mp hfix).symm
  obtain ⟨x₀,hx₀⟩ := c₀.exists_rep
  obtain ⟨v,hv,hsquare⟩ := straighten_swap S.connectedComponentMk he (firstMap i 1)
    hbne.symm x₀ hx₀ hf hall u ⟨huc,hub,huoff⟩ (by simp [tower_order h0 hi ht]; ring)
  have hvv : v*v = 1 := by
    apply embed_injective hi (Nat.succ_le_succ (hm.trans h))
    apply coset_faithful h0 hi ht N
    apply Equiv.ext
    intro x
    simp only [map_mul,map_one,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
    exact hsquare x
  let I := blockOrbit i h r c₀
  have sub : J ⊆ I := orbit_mono hm h c₀
  obtain ⟨p,hp,hpa,hpb⟩ := move_two (sub ha) (sub hb) hcin hdin hbne.symm hcd
  obtain ⟨_,⟨t,rfl⟩,ht'⟩ := tower_full_on c₀ cards m h p hp
  let k := embed i (Nat.succ_le_succ h)
  let w := embed i (Nat.succ_le_succ hm) v
  let _ : MulAction (G (N+1)) S.ConnectedComponent := MulAction.compHom _ (onBlocks (i N) r)
  have hs : SupportedSwap S.connectedComponentMk (j v) c₀ b := ⟨hv.1,hv.2.1,hv.2.2⟩
  have H := conj_supported (pr := S.connectedComponentMk) (fun _ _ => rfl) hs (k t)
  have hkc : k t • c₀ = c := (ht' _ (sub ha)).trans hpa
  have hkd : k t • b = d := (ht' _ (sub hb)).trans hpb
  rw [hkc,hkd] at H
  have hw : w*w = 1 := by simp only [w,← map_mul,hvv,map_one]
  have hsq : (t*w*t⁻¹)*(t*w*t⁻¹) = 1 := calc
    _ = t*(w*w)*t⁻¹ := by group
    _ = 1 := by simp [hw]
  refine ⟨t*w*t⁻¹,hsq,?_⟩
  change SupportedSwap S.connectedComponentMk (k _) c d
  simpa only [map_mul,map_inv,k,w,embed_comp,j] using H

end Critical.Gaetz

namespace Critical.Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem finite_from_positive (h0 : Fintype.card (G 0) = 1) {m N : ℕ} (hm : m ≤ N)
    (E : (j : Fin (N+1)) → G (j.val+1) ≃* Wreath (G 1) (j.val+1))
    (he : ∀ (j : Fin N) x, E j.succ (i (j.val+1) x) = stdIncl (G 1) (j.val+1) (E j.castSucc x)) :
    ∃ f : (n : Fin (m+1)) → G n ≃* Wreath (G 1) n,
      ∀ (n : Fin m) x, f n.succ (i n x) = stdIncl (G 1) n (f n.castSucc x) := by
  obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp h0
  let _ : Subsingleton (G 0) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  let _ : Subsingleton (Wreath (G 1) 0) := ⟨fun a b => SemidirectProduct.ext
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  let e₀ : G 0 ≃* Wreath (G 1) 0 := MulEquiv.ofBijective (1 : G 0 →* Wreath (G 1) 0)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1,Subsingleton.elim _ _⟩⟩
  let f : (j : Fin (m+1)) → G j ≃* Wreath (G 1) j :=
    Fin.cases e₀ (fun j => E ⟨j.val, by omega⟩)
  refine ⟨f,fun j => ?_⟩
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    refine Fin.cases ?_ (fun k => ?_) j
    · intro x
      obtain rfl : x = 1 := (hz x).trans (hz 1).symm
      change f (0 : Fin (m+1)).succ (i 0 1) = stdIncl (G 1) 0 (f (0 : Fin (m+1)).castSucc 1)
      simp
    · intro x
      exact he ⟨k.val, by omega⟩ x

theorem finite_from_positive_charts (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) {m N : ℕ} (hm : m ≤ N)
    (E : (j : Fin (N+1)) → Fin (j.val+1) × G 1 ↪ Cosets (i N))
    (hin : ∀ j, (chartHom (E j)).range ≤ (ambientHom i (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))).range)
    (he : ∀ (j : Fin N) (k : Fin (j.val+1)) a, E j.succ (k.castSucc,a) = E j.castSucc (k,a)) :
    ∃ f : (n : Fin (m+1)) → G n ≃* Wreath (G 1) n,
      ∀ (n : Fin m) x, f n.succ (i n x) = stdIncl (G 1) n (f n.castSucc x) := by
  choose f hf using fun j => ambient_dimension h0 hi ht _ (E j) (hin j)
  apply finite_from_positive h0 hm f
  intro j x
  apply chart_injective (E j.succ)
  exact (hf j.succ _).trans ((ambient_next _ x).trans ((hf j.castSucc x).symm.trans
    (chart_extends (E j.castSucc) (E j.succ) (he j) _).symm))

end Critical.Gaetz

namespace Critical.Gaetz

open Equiv

theorem swap_growth {X : Type} [Fintype X] [DecidableEq X] (p : Perm X) {a b : X} (hab : a ≠ b)
    (ha : p a = a) : p.support.card < (swap a b * p).support.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    rw [Perm.mem_support] at hx ⊢
    change swap a b (p x) ≠ x
    have hxa : x ≠ a := fun e => hx (e ▸ ha)
    have hpa : p x ≠ a := fun e => hxa (p.injective (e.trans ha.symm))
    by_cases hpb : p x = b
    · simpa only [hpb,swap_apply_right] using hxa.symm
    · simpa only [swap_apply_of_ne_of_ne hpa hpb] using hx
  · intro h
    have hin : a ∈ (swap a b * p).support := by simp [Perm.mem_support,Perm.mul_apply,ha,hab.symm]
    exact (Perm.notMem_support.mpr ha) (h ▸ hin)

/-- An action of a symmetric group preserving numbers of moved points has a
single active set of the natural size whenever there are at least two letters. -/
theorem symmetric_active {A X : Type} [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X]
    (ρ : Perm A →* Perm X) (hc : ∀ p, (ρ p).support.card = p.support.card)
    (hA : 2 ≤ Fintype.card A) :
    Nat.card {x : X // ∃ g, ρ g x ≠ x} = Fintype.card A := by
  classical
  let e := Fintype.equivFin A
  let s := e.symm.permCongr (finRotate (Fintype.card A))
  have hs : s.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    apply Perm.mem_support.mpr
    intro hh
    have hn : e x ∈ (finRotate (Fintype.card A)).support := by
      rw [support_finRotate_of_le hA]; exact Finset.mem_univ _
    apply (Perm.mem_support.mp hn)
    simpa [s] using congrArg e hh
  let D := (ρ s).support
  have hd : D.card = Fintype.card A := (hc s).trans (by rw [hs,Finset.card_univ])
  have swapfix (a b : A) (hab : a ≠ b) (x : X) (hx : x ∉ D) : ρ (swap a b) x = x := by
    have h2 := (hc (swap a b)).trans (Perm.card_support_swap hab)
    obtain ⟨y,z,hyz,hy⟩ := Perm.card_support_eq_two.mp h2
    have bound : (ρ (swap a b) * ρ s).support.card ≤ D.card := by
      rw [← map_mul,hc,hd]; exact Finset.card_le_univ _
    have hnot (u v : X) (hne : u ≠ v) (hp : ρ (swap a b) = swap u v) : u ∈ D := by
      by_contra hu
      exact (not_lt_of_ge bound) (hp ▸ swap_growth (ρ s) hne (Perm.notMem_support.mp hu))
    rw [hy,swap_apply_of_ne_of_ne]
    · exact fun he => hx (he ▸ hnot _ _ hyz hy)
    · exact fun he => hx (he ▸ hnot _ _ hyz.symm (hy.trans (swap_comm _ _)))
  have hfix (g : Perm A) (x : X) (hx : x ∉ D) : ρ g x = x := by
    induction g using Perm.swap_induction_on with
    | one => simp
    | swap_mul p a b hab ih => rw [map_mul,Perm.mul_apply,ih,swapfix _ _ hab _ hx]
  have hset : {x : X | ∃ g, ρ g x ≠ x} = (D : Set X) := by
    ext x
    exact ⟨fun ⟨g,hg⟩ => by by_contra hn; exact hg (hfix _ _ hn),
      fun hx => ⟨s,Perm.mem_support.mp hx⟩⟩
  change Nat.card ({x : X | ∃ g, ρ g x ≠ x} : Set X) = _
  rw [hset]
  exact (Set.ncard_coe_finset D).trans hd

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)}

def active {N a : ℕ} (i : ∀ n, G n →* G (n+1)) (h : a ≤ N+1) : Set (Cosets (i N)) :=
  {x | ∃ g : G a, ambientHom i h g x ≠ x}

theorem count_active (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i 1) {m N : ℕ} (hle : m ≤ N) (hm : 1 ≤ m) :
    Nat.card (active i (Nat.succ_le_succ hle)) = m+1 := by
  classical
  let A := Cosets (i m)
  let X := Cosets (i N)
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype X := Fintype.ofFinite X
  have hcard : Fintype.card A = m+1 := by simpa [A,Nat.card_eq_fintype_card] using index_eq hi ht m
  let p := MulAction.toPermHom (G (m+1)) A
  have hbij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨coset_faithful h0 hi ht m,by simp [tower_order h0 hi ht,Fintype.card_perm,hcard]⟩
  let e := MulEquiv.ofBijective p hbij
  let j := ambientHom i (Nat.succ_le_succ hle)
  let ρ := j.comp e.symm.toMonoidHom
  have hs {P : Type} [Fintype P] [DecidableEq P] (σ : Perm P) :
      σ.support.card = Nat.card {x : P // σ x ≠ x} := by
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype,Perm.support]
  have hc (g : Perm A) : (ρ g).support.card = g.support.card := by
    rw [hs,hs]
    change Nat.card {x : X // embed i (Nat.succ_le_succ hle) (e.symm g) • x ≠ x} = _
    rw [card_support,embed_moved hi ht hle,← card_support]
    have he : p (e.symm g) = g := e.apply_symm_apply _
    change Nat.card {x : A // p (e.symm g) x ≠ x} = Nat.card {x : A // g x ≠ x}
    rw [he]
  have h := symmetric_active ρ hc (by omega)
  have heq : {x : X | ∃ g, ρ g x ≠ x} = active i (Nat.succ_le_succ hle) := by
    ext x
    exact ⟨fun ⟨g,hg⟩ => ⟨e.symm g,hg⟩,fun ⟨g,hg⟩ => ⟨e g,by simpa [ρ,j] using hg⟩⟩
  change Nat.card ({x : X | ∃ g, ρ g x ≠ x} : Set X) = _ at h
  rw [heq,hcard] at h
  exact h

end Critical.Gaetz

namespace Critical.Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem standard_of_two_le (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 2 ≤ r) : StandardInitialSegments i := by
  classical
  intro m
  obtain ⟨n,hn,hc⟩ := high_components h0 hi ht hr (m+1)
  let N := n+1
  let S := suppGraph (i N) r
  let pr := S.connectedComponentMk
  obtain ⟨c₀,home'⟩ := first_block h0 hi ht hr hc
  have home (a : G 1) (ha : a ≠ 1) (x : Cosets (i N)) :
      firstMap i N a • x ≠ x ↔ x ∈ c₀.supp := by
    have hh := home' a ha x
    have he := embed_first (i := i) (Nat.zero_le N) a
    change embed i _ a = firstMap i N a at he
    rwa [he] at hh
  have cards := fun a (ha : a ≤ N) => tower_orbit_count h0 hi ht hr ha c₀ home
  let I (j : Fin (N+1)) := blockOrbit i (Nat.le_of_lt_succ j.isLt) r c₀
  let ρ (j : Fin (N+1)) := ambientHom i (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
  let T (j : Fin (N+1)) := {E : BlockChart (G 1) (Cosets (i N)) S.ConnectedComponent pr (j.val+1) (I j) //
    (chartHom E.coords).range ≤ (ρ j).range}
  have start : Nonempty (T 0) := by
    have hI : I 0 = {c₀} := by
      obtain ⟨c,hh⟩ := Set.ncard_eq_one.mp (cards 0 (Nat.zero_le N))
      have hin : c₀ ∈ I 0 := in_blockOrbit _ _
      change I 0 = {c} at hh
      rw [hh,Set.mem_singleton_iff] at hin
      rwa [hin]
    obtain ⟨x₀,hx⟩ := c₀.exists_rep
    obtain ⟨E,hE⟩ := first_chart (firstMap i N) pr c₀ (I 0) hI x₀ hx
      ((hc c₀).trans (by simpa using (tower_order h0 hi ht 1).symm)) home
    refine ⟨⟨E, fun z hz => ?_⟩⟩
    obtain ⟨a,ha⟩ := hE hz
    refine ⟨a,?_⟩
    change (MulAction.toPermHom _ _) (embed i _ a) = z
    have he := embed_first (i := i) (Nat.zero_le N) a
    exact (congrArg (MulAction.toPermHom (G (N+1)) (Cosets (i N))) he).trans ha
  have step (j : Fin N) (t : T j.castSucc) : ∃ t' : T j.succ,
      ∀ k a, t'.val.coords (k.castSucc,a) = t.val.coords (k,a) := by
    let b : Fin (j.val+1) := 0
    let c := (t.val.names b).val
    have sub : I j.castSucc ⊆ I j.succ := orbit_mono (Nat.le_succ j.val) j.isLt c₀
    have hcard : (I j.succ).ncard = (I j.castSucc).ncard + 1 := by
      change Nat.card (blockOrbit i _ r c₀) = Nat.card (blockOrbit i _ r c₀) + 1
      rw [cards,cards]; rfl
    obtain ⟨d,hd,hJ⟩ := one_more sub hcard
    have hcold : c ∈ I j.castSucc := (t.val.names b).property
    have hcd : c ≠ d := fun he => hd (he ▸ hcold)
    have hdin : d ∈ I j.succ := hJ ▸ Set.mem_insert _ _
    obtain ⟨g,hgg,hgc,hgd,hgo⟩ := pure_lifts h0 hi ht (by omega : 1 ≤ j.val+1) j.isLt
      hc c₀ home cards (sub hcold) hdin hcd
    let u := ρ j.succ g
    have hu (x : Cosets (i N)) : u (u x) = x := by
      change (ρ j.succ g * ρ j.succ g) x = x
      rw [← map_mul,hgg,map_one]; rfl
    have hupr (x : Cosets (i N)) : pr (u x) = Equiv.swap c d (pr x) := by
      by_cases h : pr x = c
      · change blockHom i j.isLt r g (pr x) = _
        rw [h,hgc,Equiv.swap_apply_left]
      by_cases h' : pr x = d
      · change blockHom i j.isLt r g (pr x) = _
        rw [h',hgd,Equiv.swap_apply_right]
      exact (congrArg pr (hgo x h h')).trans (Equiv.swap_apply_of_ne_of_ne h h').symm
    obtain ⟨E,he,hg⟩ := extend_chart t.val b d hd hJ u hu hupr hgo
    refine ⟨⟨E,chart_step (ρ j.succ) _ _ b he ?_ ⟨g,hg.symm⟩⟩,he⟩
    intro w hw
    obtain ⟨a,ha⟩ := t.property hw
    exact ⟨i _ a,(ambient_next _ a).trans ha⟩
  obtain ⟨p,hp⟩ := finite_path T (fun j t t' => ∀ k a, t'.val.coords (k.castSucc,a) = t.val.coords (k,a))
    start.some step
  exact finite_from_positive_charts h0 hi ht (by dsimp [N]; omega : m ≤ N)
    (fun j => (p j).val.coords) (fun j => (p j).property) hp

end Critical.Gaetz

namespace Critical.Gaetz

open Equiv

theorem on_subset_full {K X : Type} [Group K] [Finite K] [Finite X] (ρ : K →* Perm X)
    (hi : Function.Injective ρ) (U : Set X) (hc : Nat.card K = (Nat.card U).factorial)
    (hm : ∀ g x, ρ g x ≠ x → x ∈ U) (p : Perm X) (hp : ∀ x, p x ≠ x → x ∈ U) :
    p ∈ ρ.range := by
  classical
  let l := Perm.ofSubtype (p := fun x => x ∈ U)
  have extend (q : Perm X) (h : ∀ x, q x ≠ x → x ∈ U) : q ∈ l.range := by
    have mem (x : X) : q x ∈ U ↔ x ∈ U := by
      by_cases he : q x = x
      · rw [he]
      exact iff_of_true (h (q x) (q.injective.ne he)) (h _ he)
    exact ⟨q.subtypePerm mem,Perm.ofSubtype_subtypePerm mem h⟩
  have sub : ρ.range ≤ l.range := by rintro _ ⟨g,rfl⟩; exact extend _ (hm g)
  let _ := Fintype.ofFinite U
  have hc' : Nat.card ρ.range = Nat.card l.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,hc,
      ← Nat.card_congr (MonoidHom.ofInjective (f := l) Perm.ofSubtype_injective).toEquiv]
    simp [Fintype.card_perm,Nat.card_eq_fintype_card]
  rw [Subgroup.eq_of_le_of_card_ge sub hc'.ge]
  exact extend _ hp

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)}

theorem one_chart_range (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i 1) {m N : ℕ} (h : m ≤ N+1) (U : Set (Cosets (i N)))
    (hU : Nat.card U = m) (hsub : active i h ⊆ U)
    (E : BlockChart (G 1) (Cosets (i N)) (Cosets (i N)) id m U) :
    (chartHom E.coords).range ≤ (ambientHom i h).range := by
  rintro _ ⟨w,rfl⟩
  apply on_subset_full (ambientHom i h)
    ((coset_faithful h0 hi ht N).comp (embed_injective hi h)) U
    (by simp [tower_order h0 hi ht, hU])
    (fun g x hx => hsub ⟨g,hx⟩)
  intro x hx
  by_contra hn
  apply hx
  apply chart_outside
  rintro ⟨⟨j,a⟩,rfl⟩
  apply hn
  change id (E.coords (j,a)) ∈ U
  rw [E.block]
  exact (E.names j).property

theorem standard_of_one (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i 1) : StandardInitialSegments i := by
  classical
  intro m
  let N := m+1
  let X := Cosets (i N)
  let hle (j : Fin (N+1)) := Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)
  let A (j : Fin (N+1)) := active i (hle j)
  let one : Fin (N+1) := ⟨1,by dsimp [N]; omega⟩
  have hA (j : Fin (N+1)) (h : 1 ≤ j.val) : Nat.card (A j) = j.val+1 :=
    count_active h0 hi ht (Nat.le_of_lt_succ j.isLt) h
  have hp := hA one (by rfl)
  obtain ⟨⟨x₀,hx₀⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (A one) by rw [hp]; omega)).1
  let I (j : Fin (N+1)) : Set X := if j.val = 0 then {x₀} else A j
  have cards (j : Fin (N+1)) : (I j).ncard = j.val+1 := by
    by_cases h : j.val = 0
    · simp only [I,if_pos h,Set.ncard_singleton,h]
    · simp only [I,if_neg h]
      exact hA j (by omega)
  have h1 : Fintype.card (G 1) = 1 := by simpa using tower_order h0 hi ht 1
  obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp h1
  let _ : Subsingleton (G 1) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  have sub (j : Fin (N+1)) : A j ⊆ I j := by
    by_cases h : j.val = 0
    · obtain rfl : j = 0 := Fin.ext h
      rintro x ⟨g,hg⟩
      have hh : g = 1 := (hz g).trans (hz 1).symm
      exact False.elim (hg (hh ▸ Equiv.congr_fun (ambientHom i (hle 0)).map_one x))
    · simp only [I,if_neg h,Set.Subset.rfl]
  have nest (j : Fin N) : I j.castSucc ⊆ I j.succ := by
    by_cases h : j.val = 0
    · have h' : j.castSucc.val = 0 := h
      have h'' : j.succ = one := Fin.ext (by simp [one,h])
      rw [show I j.castSucc = {x₀} by simp only [I,if_pos h'],h'']
      change {x₀} ⊆ if (1 : ℕ) = 0 then {x₀} else A one
      rw [if_neg (by decide)]
      exact (Set.singleton_subset_iff.mpr hx₀ : ({x₀} : Set X) ⊆ A one)
    · have h' : j.castSucc.val ≠ 0 := h
      simp only [I,h',if_false,Fin.val_succ,Nat.succ_ne_zero]
      rintro x ⟨g,hg⟩
      exact ⟨i _ g, by rwa [ambient_next]⟩
  let T (j : Fin (N+1)) := BlockChart (G 1) X X id (j.val+1) (I j)
  have start : Nonempty (T 0) := by
    let e : Fin 1 ≃ I 0 := (Fintype.equivFinOfCardEq (show Fintype.card (I 0) = 1 by rw [← Nat.card_eq_fintype_card]; exact cards 0)).symm
    let E : Fin 1 × G 1 ↪ X := ⟨fun p => (e p.1).val,by
      intro a b h
      exact Prod.ext (e.injective (Subtype.ext h)) (Subsingleton.elim _ _)⟩
    exact ⟨⟨e,E,fun _ _ => rfl,fun x hx => ⟨(e.symm ⟨x,hx⟩,1),congrArg Subtype.val (e.apply_symm_apply _)⟩⟩⟩
  have step (j : Fin N) (t : T j.castSucc) : ∃ t' : T j.succ,
      ∀ k a, t'.coords (k.castSucc,a) = t.coords (k,a) := by
    obtain ⟨d,hd,hJ⟩ := one_more (nest j) (by rw [cards,cards]; rfl)
    let b : Fin (j.val+1) := 0
    let c := (t.names b).val
    obtain ⟨E,he,_⟩ := extend_chart t b d hd hJ (swap c d) (fun x => swap_apply_self _ _ _)
      (fun _ => rfl) (fun _ hc hd => swap_apply_of_ne_of_ne hc hd)
    exact ⟨E,he⟩
  obtain ⟨p,hp⟩ := finite_path T (fun j t t' => ∀ k a, t'.coords (k.castSucc,a) = t.coords (k,a)) start.some step
  exact finite_from_positive_charts h0 hi ht (Nat.le_succ m) (fun j => (p j).coords)
    (fun j => one_chart_range h0 hi ht (hle j) _ (cards j) (sub j) (p j)) hp

end Critical.Gaetz

namespace Critical.Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem standard_tower (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (hr : 0 < r) (ht : IsDualTower i r) : StandardInitialSegments i := by
  by_cases hh : r = 1
  · subst r; exact standard_of_one h0 hi ht
  · exact standard_of_two_le h0 hi ht (by omega)

theorem tower_classification (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (hr : 0 < r) (ht : IsDualTower i r) :
    Fintype.card (G 1) = r ∧ ∃ e : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, e (n+1) (i n x) = stdIncl (G 1) n (e n x) :=
  ⟨by simpa using tower_order h0 hi ht 1,glue_wreath i (standard_tower h0 hi hr ht)⟩

theorem of_standard_branching (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (hr : 0 < r) (ht : IsDualTower i r) (hb : WreathBranching (G 1)) :
    HasYoungBranching i ∧ Fintype.card (G 1) = r ∧ ∀ n, Nonempty (G n ≃* Wreath (G 1) n) :=
  assemble h0 hi ht (standard_tower h0 hi hr ht) hb

end Critical.Gaetz
