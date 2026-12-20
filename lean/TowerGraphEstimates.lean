import TowerUyarGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
The quantitative graph claims of §9. The classification proof in TowerUyarGraph
only needs arbitrarily high ranks. This estimate gives the exact degree
and automorphism bounds and covers every sufficiently high rank.
-/

namespace Critical.Gaetz
open SimpleGraph
open scoped Classical

/-- A mover through a vertex supplies at most r−1 other vertices. -/
theorem support_degree {A B : Type} [Group A] [Group B] [Fintype B]
    (i : A →* B) (r m : ℕ) (q : Cosets i)
    (h : Nat.card {x : {x : B // moved i x = r} // x.val • q ≠ q} = m) :
    Nat.card ((suppGraph i r).neighborSet q) ≤ m*(r-1) := by
  let E := {x : {x : B // moved i x = r} // x.val • q ≠ q}
  let F (x : E) := {z : Cosets i // x.val.val • z ≠ z}
  let point (x : E) : F x := ⟨q,x.property⟩
  let edges := Σ x : E, {z : F x // z ≠ point x}
  have hn (z : (suppGraph i r).neighborSet q) : ∃ e : edges, e.2.val.val = z.val := by
    obtain ⟨hne,x,hx,hq,hz⟩ := z.property
    exact ⟨⟨⟨⟨x,hx⟩,hq⟩,⟨⟨z.val,hz⟩,fun e => hne (congrArg Subtype.val e.symm)⟩⟩,rfl⟩
  have inj : Function.Injective (fun z => (hn z).choose) := by
    intro z y e
    exact Subtype.ext ((hn z).choose_spec.symm.trans
      ((congrArg (fun edge : edges => edge.2.val.val) e).trans (hn y).choose_spec))
  have hs (x : E) : Nat.card {z : F x // z ≠ point x} = r-1 := by
    letI : Fintype (F x) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) ((card_support i x.val.val).trans x.val.property)
  apply (Nat.card_le_card_of_injective _ inj).trans_eq
  change Nat.card (Σ x : E, {z : F x // z ≠ point x}) = _
  rw [Nat.card_sigma]
  simp only [hs,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
  exact congrArg (· * (r-1)) h

/-- Uniform factorial estimate for every large N, including nonmultiples of r+1. -/
theorem many_components (r C : ℕ) (hr : 0 < r) (hC : 0 < C) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ t : ℕ,
      r^N * N.factorial ≤ C^(r*N) * t.factorial → r*N < (r+1)*t := by
  let B := C^(r*(2*(r+1)))
  refine ⟨(B+1)*(r+1),fun N hN t h => ?_⟩
  let k := N/(r+1)
  have hk : B+1 ≤ k := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hN
  have hs : k*(r+1) ≤ N := Nat.div_mul_le_self _ _
  have he : N < (k+1)*(r+1) := by
    by_contra! hf
    have hc : k+1 ≤ k := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hf
    omega
  have hk' : k ≤ N := (Nat.le_mul_of_pos_right k (Nat.succ_pos _)).trans hs
  have hbase : B < N-k+1 := by
    rw [Nat.mul_succ] at hs
    have := Nat.le_mul_of_pos_right k hr
    omega
  have hexp : N ≤ 2*(r+1)*k := by
    have hl : k+1 ≤ 2*k := by omega
    exact he.le.trans ((Nat.mul_le_mul_right (r+1) hl).trans_eq (by ring))
  have hp : C^(r*N) < (N-k+1)^k := calc
    _ ≤ C^(r*(2*(r+1)*k)) := Nat.pow_le_pow_right hC (Nat.mul_le_mul_left _ hexp)
    _ = B^k := by rw [← mul_assoc, pow_mul]
    _ < (N-k+1)^k := Nat.pow_lt_pow_left hbase (by omega)
  by_contra! ht
  have ht' : t ≤ N-k := by
    apply Nat.le_sub_of_add_le
    apply Nat.le_of_mul_le_mul_left (c := r+1) _ (by omega)
    rw [Nat.mul_add, mul_comm (r+1) k, Nat.succ_mul r N]
    exact Nat.add_le_add ht hs
  have hu : C^(r*N)*t.factorial < N.factorial := calc
    _ ≤ C^(r*N)*(N-k).factorial := Nat.mul_le_mul_left _ (Nat.factorial_le ht')
    _ < (N-k+1)^k*(N-k).factorial := Nat.mul_lt_mul_of_pos_right hp (Nat.factorial_pos _)
    _ ≤ (N-k+k).factorial := by rw [mul_comm]; exact Nat.factorial_mul_pow_le_factorial
    _ = N.factorial := by rw [Nat.sub_add_cancel hk']
  exact hu.not_ge ((Nat.le_mul_of_pos_left _ (pow_pos hr _)).trans h)

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

/-- The support graph has maximum degree at most (r−1)². -/
theorem tower_degree (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) (q : Cosets (i (n+1))) :
    Nat.card ((suppGraph (i (n+1)) r).neighborSet q) ≤ (r-1)^2 := by
  rw [sq]
  exact support_degree _ _ _ _ (movers_through h0 hi ht hr n q)

end Critical.Gaetz

/-
Counting automorphisms with the factor b · D^(b−1) per component.
Use one root in each fixed-size component and one earlier neighbor at
each other vertex. An automorphism is determined by the permutation
of components, image slots for roots, and incident-edge slots elsewhere.
-/

namespace Critical.Gaetz
open SimpleGraph
open scoped Classical

private theorem equal_fiber_slots {X C : Type} {b : ℕ} (p : X → C)
    (slot : ∀ c, {x : X // p x = c} ↪ Fin b)
    (x y : X) (h : p x = p y)
    (he : slot (p x) ⟨x,rfl⟩ = slot (p y) ⟨y,rfl⟩) : x = y := by
  have hs (a d : C) (ha : p x = a) (hd : p y = d) (eq : a = d)
      (e : slot a ⟨x,ha⟩ = slot d ⟨y,hd⟩) : x = y := by
    cases eq
    exact congrArg Subtype.val ((slot a).injective e)
  exact hs _ _ rfl rfl h he

variable {X : Type} [Fintype X] (S : SimpleGraph X)

omit [Fintype X] in
private theorem nearer_root {x q : X} (h : S.Reachable x q) (hx : x ≠ q) :
    ∃ y, S.Adj y x ∧ S.dist y q < S.dist x q := by
  obtain ⟨w,hw⟩ := h.exists_walk_length_eq_dist
  cases w with
  | nil => exact False.elim (hx rfl)
  | cons he w =>
    exact ⟨_,he.symm,by rw [← hw,Walk.length_cons]; exact Nat.lt_succ_of_le (dist_le w)⟩

theorem sharp_graph_bound (b D : ℕ)
    (hb : ∀ c : S.ConnectedComponent, Nat.card c.supp = b)
    (hd : ∀ x, Nat.card (S.neighborSet x) ≤ D) :
    Nat.card (S ≃g S) ≤ (b * D^(b-1))^(Nat.card S.ConnectedComponent) *
      (Nat.card S.ConnectedComponent).factorial := by
  letI : Fintype S.ConnectedComponent := Fintype.ofFinite _
  letI (x : X) : Fintype (S.neighborSet x) := Fintype.ofFinite _
  letI (c : S.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  let root (c : S.ConnectedComponent) := c.nonempty_supp.choose
  have root_mem (c) : S.connectedComponentMk (root c) = c := c.nonempty_supp.choose_spec
  let slot (c : S.ConnectedComponent) : c.supp ↪ Fin b :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hb])).toEmbedding
  let position (x : X) := slot (S.connectedComponentMk x) ⟨x,rfl⟩
  let label (x : X) : S.neighborSet x ↪ Fin D := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hd x))
  let other (c : S.ConnectedComponent) := {x : c.supp // x.val ≠ root c}
  have step (c) (x : other c) : ∃ y, S.Adj y x.val.val ∧
      S.dist y (root c) < S.dist x.val.val (root c) :=
    nearer_root S (ConnectedComponent.exact
      ((show S.connectedComponentMk x.val.val = c from x.val.property).trans (root_mem c).symm)) x.property
  let parent (c) (x : other c) := (step c x).choose
  let edge (f : S ≃g S) (c) (x : other c) : Fin D :=
    label (f (parent c x)) ⟨f x.val.val, f.map_rel_iff.mpr (step c x).choose_spec.1⟩
  let code (f : S ≃g S) := (f.connectedComponentEquiv, fun c => (position (f (root c)),edge f c))
  have hin : Function.Injective code := by
    intro f g he
    have hc : f.connectedComponentEquiv = g.connectedComponentEquiv := congrArg Prod.fst he
    have hr (c : S.ConnectedComponent) : f (root c) = g (root c) := by
      apply equal_fiber_slots S.connectedComponentMk slot
      · exact DFunLike.congr_fun hc (S.connectedComponentMk (root c))
      exact congrArg (fun t => (t.2 c).1) he
    have hnext (c) (x : other c) (h : f (parent c x) = g (parent c x)) :
        f x.val.val = g x.val.val := by
      have hs : edge f c x = edge g c x := congrArg (fun t => (t.2 c).2 x) he
      have same (a d : X) (ha : S.Adj a (f x.val.val)) (hd' : S.Adj d (g x.val.val)) (eq : a = d)
          (e : label a ⟨f x.val.val,ha⟩ = label d ⟨g x.val.val,hd'⟩) : f x.val.val = g x.val.val := by
        subst d
        exact congrArg Subtype.val ((label a).injective e)
      exact same _ _ (f.map_rel_iff.mpr (step c x).choose_spec.1)
        (g.map_rel_iff.mpr (step c x).choose_spec.1) h hs
    have agree (c : S.ConnectedComponent) (k : ℕ) (x : X)
        (hx : S.connectedComponentMk x = c) (hk : S.dist x (root c) ≤ k) : f x = g x := by
      induction k generalizing x with
      | zero =>
        have hr' := ConnectedComponent.exact (hx.trans (root_mem c).symm)
        rw [hr'.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)]
        exact hr c
      | succ k ih =>
        by_cases h : x = root c
        · rw [h]; exact hr c
        let y : other c := ⟨⟨x,hx⟩,h⟩
        apply hnext c y
        apply ih
        · exact (ConnectedComponent.connectedComponentMk_eq_of_adj (step c y).choose_spec.1).trans hx
        · exact Nat.le_of_lt_succ (lt_of_lt_of_le (step c y).choose_spec.2 hk)
    ext x
    exact agree _ _ x rfl le_rfl
  have hother (c) : Fintype.card (other c) = b-1 := by
    let q : c.supp := ⟨root c,root_mem c⟩
    have eq : (fun x : c.supp => x.val ≠ root c) = (fun x => ¬ x = q) := by
      funext x
      exact propext (not_congr Subtype.ext_iff.symm)
    change Fintype.card {x : c.supp // x.val ≠ root c} = b-1
    rw [← Nat.card_eq_fintype_card,eq,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,← Nat.card_eq_fintype_card,hb]
  have h := Nat.card_le_card_of_injective code hin
  change Nat.card (S ≃g S) ≤ Nat.card (Equiv.Perm S.ConnectedComponent ×
    ((c : S.ConnectedComponent) → Fin b × (other c → Fin D))) at h
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Equiv.Perm _),Fintype.card_perm,
    Nat.card_eq_fintype_card (α := (c : S.ConnectedComponent) → Fin b × (other c → Fin D)),
    Fintype.card_pi] at h
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hother,Finset.prod_const,
    Finset.card_univ] at h
  rw [Nat.card_eq_fintype_card (α := S.ConnectedComponent),mul_comm]
  exact h

end Critical.Gaetz

/-
The factorial and exponential inequalities in §9, with an explicit constant.
The support graph has t components of the same size b. We work at rank n+2.
-/

namespace Critical.Gaetz
open SimpleGraph
open scoped Classical

theorem support_exp_bound (b D t : ℕ) (hD : 0 < D) :
    (b * D^(b-1))^t ≤ (2*D)^(b*t) := by
  rw [pow_mul,mul_pow 2 D b]
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right hD (Nat.sub_le _ _))

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem support_estimates (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r) (n : ℕ) :
    let S := suppGraph (i (n+1)) r
    let D := (r-1)^2
    let t := Nat.card S.ConnectedComponent
    ∃ b : ℕ, r ≤ b ∧ (∀ c : S.ConnectedComponent, Nat.card c.supp = b) ∧
      b*t = r*(n+2) ∧
      r^(n+2) * (n+2).factorial ≤ (b * D^(b-1))^t * t.factorial ∧
      (b * D^(b-1))^t * t.factorial ≤ (2*D)^(r*(n+2)) * t.factorial := by
  intro S D t
  let X := Cosets (i (n+1))
  letI : Fintype X := Fintype.ofFinite _
  letI : Fintype S.ConnectedComponent := Fintype.ofFinite _
  let q : X := QuotientGroup.mk 1
  let c := S.connectedComponentMk q
  let b := Nat.card c.supp
  have he (d : S.ConnectedComponent) : Nat.card d.supp = b := by
    obtain ⟨z,hz⟩ := d.nonempty_supp
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (G (n+2)) q z
    let f := graphPerm (i (n+1)) r g
    have hd : f.connectedComponentEquiv c = d := by
      change S.connectedComponentMk (g • q) = d
      rwa [hg]
    rw [← hd,← Nat.card_congr (ConnectedComponent.isoEquivSupp f c)]
  have hl : r ≤ b := by
    have hm := movers_through h0 hi ht (by omega) n q
    have hpos : 0 < Nat.card {x : {x : G (n+2) // moved (i (n+1)) x = r} // x.val • q ≠ q} := by omega
    obtain ⟨⟨⟨x,hx⟩,hp⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact component_large _ r q x hx hp
  have hbt : b*t = r*(n+2) := by
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv S.connectedComponentMk)
    rw [Nat.card_sigma] at h
    change (∑ d : S.ConnectedComponent, Nat.card d.supp) = Nat.card X at h
    simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at h
    rw [mul_comm]
    exact h.trans (index_eq hi ht _)
  refine ⟨b,hl,he,hbt,?_,?_⟩
  · have hg := sharp_graph_bound S b D he (tower_degree h0 hi ht (by omega) n)
    have hin : Function.Injective (graphPerm (i (n+1)) r) := by
      intro x y e
      exact coset_faithful h0 hi ht (n+1) (congrArg (fun f => f.toEquiv) e)
    letI : Finite (S ≃g S) := Finite.of_injective (fun f : S ≃g S => (f : X → X)) DFunLike.coe_injective
    have h := (Nat.card_le_card_of_injective _ hin).trans hg
    rwa [Nat.card_eq_fintype_card (α := G (n+2)), tower_order h0 hi ht] at h
  · rw [← hbt]
    exact Nat.mul_le_mul_right _ (support_exp_bound b D t (pow_pos (by omega) _))

/-- At every sufficiently large rank, all minimal support components have size r. -/
theorem eventually_components (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r) :
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n+2 → ∀ c : (suppGraph (i (n+1)) r).ConnectedComponent,
      Nat.card c.supp = r := by
  obtain ⟨L,hL⟩ := many_components r (2 * (r-1)^2)
    (by omega) (Nat.mul_pos (by decide) (pow_pos (by omega) _))
  refine ⟨L,fun n hn c => ?_⟩
  obtain ⟨b,hl,he,hbt,hg,hu⟩ := support_estimates h0 hi ht hr n
  rw [he]
  have hc := hL (n+2) hn _ (hg.trans hu)
  rw [← hbt] at hc
  exact le_antisymm (le_of_not_gt (fun h => hc.not_ge (Nat.mul_le_mul_right _ h))) hl

end Critical.Gaetz
