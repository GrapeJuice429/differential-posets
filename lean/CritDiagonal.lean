import CritBlocks
import Mathlib.Tactic.Ring

/-!
# Integer Smith diagonals, including singular maps

A diagonal presentation here is a basis of the ambient lattice in which
membership in the image is precisely coordinatewise divisibility. An entry
zero forces the corresponding coordinate to vanish. We start from Mathlib's
PID submodule theorem, then implement a unimodular two-coordinate change to
put the diagonal into divisibility order.
-/

noncomputable section
namespace Critical
open Module Submodule Finset

variable {A : Type} [AddCommGroup A] {n : ℕ} {H : Submodule ℤ A}
  {s : Fin n → ℕ}

/-- The image lattice has diagonal entries `s` in integer coordinates. -/
def Diagonal (H : Submodule ℤ A) (s : Fin n → ℕ) : Prop :=
  ∃ e : A ≃ₗ[ℤ] (Fin n → ℤ), ∀ x, x ∈ H ↔ ∀ i, (s i : ℤ) ∣ e x i

/-- Divisibility order, including any trailing zeros. -/
def DivChain (s : Fin n → ℕ) : Prop := ∀ i j, i ≤ j → s i ∣ s j

/-- An integer Smith form of the map `T`. -/
structure Smith (T : Module.End ℤ A) (s : Fin n → ℕ) : Prop where
  diagonal : Diagonal (LinearMap.range T) s
  chain : DivChain s

theorem Diagonal.rank (h : Diagonal H s) : finrank ℤ A = n := by
  obtain ⟨e,_⟩ := h
  rw [e.finrank_eq, finrank_pi, Fintype.card_fin]

/-- Pass from an integer diagonal to the actual quotient group. -/
theorem Diagonal.quotient (h : Diagonal H s) :
    Nonempty ((A ⧸ H) ≃ₗ[ℤ] (∀ i, ZMod (s i))) := by
  obtain ⟨e,he⟩ := h
  let g : A →ₗ[ℤ] (∀ i, ZMod (s i)) :=
    LinearMap.pi fun i => (Int.castAddHom (ZMod (s i))).toIntLinearMap.comp
      ((LinearMap.proj i).comp e.toLinearMap)
  have hg : LinearMap.ker g = H := by
    ext x
    rw [LinearMap.mem_ker, he, funext_iff]
    exact forall_congr' fun i => ZMod.intCast_zmod_eq_zero_iff_dvd (e x i) (s i)
  have hs : Function.Surjective g := by
    intro y
    choose z hz using fun i => ZMod.intCast_surjective (y i)
    refine ⟨e.symm z, ?_⟩
    change (fun i => ((e (e.symm z) i : ℤ) : ZMod (s i))) = y
    rw [LinearEquiv.apply_symm_apply]
    exact funext hz
  exact ⟨(Submodule.quotEquivOfEq _ _ hg.symm).trans (g.quotKerEquivOfSurjective hs)⟩

theorem Smith.cokernel {T : Module.End ℤ A} (h : Smith T s) :
    Nonempty (Coker T ≃ₗ[ℤ] (∀ i, ZMod (s i))) := h.diagonal.quotient

theorem diagonal_exists [Module.Free ℤ A] [Module.Finite ℤ A] (H : Submodule ℤ A) :
    ∃ s : Fin (finrank ℤ A) → ℕ, Diagonal H s := by
  classical
  obtain ⟨k,b,c,f,a,h⟩ := H.smithNormalForm (finBasis ℤ A)
  let d : Fin (finrank ℤ A) → ℤ := Function.extend f a 0
  have hd : ∀ i, d (f i) = a i := f.injective.extend_apply a 0
  have hdz : ∀ j, (¬∃ i, f i = j) → d j = 0 :=
    fun j hj => Function.extend_apply' (f := f) a 0 j hj
  have he : ∀ (u : Fin k → ℤ) i,
      b.equivFun (∑ j, u j • (c j : A)) (f i) = a i * u i := by
    intro u i
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem i (mem_univ i)]
    · simp only [h,map_smul,Pi.smul_apply, Basis.equivFun_self, if_true,smul_eq_mul,
        mul_one,mul_comm]
    · intro j _ hji
      simp only [h,map_smul,Pi.smul_apply, Basis.equivFun_self, if_neg (f.injective.ne hji),
        smul_zero]
  have hz : ∀ (u : Fin k → ℤ) j, (¬∃ i, f i = j) →
      b.equivFun (∑ i, u i • (c i : A)) j = 0 := by
    intro u j hj
    rw [map_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp only [h,map_smul,Pi.smul_apply, Basis.equivFun_self,
      if_neg (show f i ≠ j from fun he => hj ⟨i,he⟩), smul_zero]
  refine ⟨fun j => (d j).natAbs, b.equivFun, ?_⟩
  intro x
  simp only [c.mem_submodule_iff', Int.natAbs_dvd]
  constructor
  · rintro ⟨u,rfl⟩ j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [he, hd]
      exact dvd_mul_right _ _
    · rw [hz u j hj]; exact dvd_zero _
  · intro hx
    choose u hu using hx
    refine ⟨fun i => u (f i), b.equivFun.injective ?_⟩
    funext j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [he,hu,hd]
    · rw [hz _ j hj,hu,hdz j hj,zero_mul]

/-- The elementary gcd/lcm operation, including the case of one zero entry. -/
def pairStep (s : Fin n → ℕ) (i j k : Fin n) : ℕ :=
  if k = i then Nat.gcd (s i) (s j) else if k = j then Nat.lcm (s i) (s j) else s k

private def pairMap (i j : Fin n) (a b c d : ℤ) : Module.End ℤ (Fin n → ℤ) :=
  LinearMap.pi fun k =>
    if k = i then a • LinearMap.proj i + b • LinearMap.proj j
    else if k = j then c • LinearMap.proj i + d • LinearMap.proj j
    else LinearMap.proj k

private theorem pairMap_apply (i j : Fin n) (a b c d : ℤ) (x : Fin n → ℤ) (k : Fin n) :
    pairMap i j a b c d x k =
      if k = i then a*x i + b*x j else if k = j then c*x i + d*x j else x k := by
  rw [pairMap, LinearMap.pi_apply]
  split
  · rfl
  · split <;> rfl

private theorem pair_inverse (i j : Fin n) (hij : i ≠ j)
    (u v a b : ℤ) (h : u*a + v*b = 1) :
    (pairMap i j a v b (-u)).comp (pairMap i j u v b (-a)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext k
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  by_cases hki : k = i
  · subst k
    simp only [pairMap_apply, if_true, if_neg hij.symm]
    calc
      _ = (u*a + v*b) * x i := by ring
      _ = x i := by rw [h, one_mul]
  · by_cases hkj : k = j
    · subst k
      simp only [pairMap_apply, if_true, if_neg hij.symm]
      calc
        _ = (u*a + v*b) * x j := by ring
        _ = x j := by rw [h, one_mul]
    · simp only [pairMap_apply, if_neg hki, if_neg hkj]

private theorem pair_coefficients {x y : ℕ} (hg : 0 < Nat.gcd x y) :
    ∃ u v a b : ℤ, u*a + v*b = 1 ∧ (x : ℤ) = (Nat.gcd x y : ℤ) * a ∧
      (y : ℤ) = (Nat.gcd x y : ℤ) * b ∧ (Nat.lcm x y : ℤ) = b*x ∧
      (Nat.lcm x y : ℤ) = a*y := by
  obtain ⟨a,ha⟩ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x y)
  obtain ⟨b,hb⟩ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right x y)
  have hn : (Nat.gcd x y : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hg.ne'
  have hl : (Nat.gcd x y : ℤ) * Nat.lcm x y = (x : ℤ) * y := by
    exact_mod_cast Nat.gcd_mul_lcm x y
  refine ⟨Nat.gcdA x y,Nat.gcdB x y,a,b,?_,ha,hb,?_,?_⟩
  · apply mul_left_cancel₀ hn
    rw [mul_one]
    have h := Nat.gcd_eq_gcd_ab x y
    rw [ha,hb] at h
    exact (by ring : (Nat.gcd x y : ℤ) * (Nat.gcdA x y * a + Nat.gcdB x y * b) =
      (Nat.gcd x y : ℤ) * a * Nat.gcdA x y + (Nat.gcd x y : ℤ) * b * Nat.gcdB x y).trans h.symm
  · apply mul_left_cancel₀ hn
    rw [hl, ← mul_assoc, ← hb, mul_comm]
  · apply mul_left_cancel₀ hn
    rw [hl, ← mul_assoc, ← ha]

theorem Diagonal.pair (h : Diagonal H s) {i j : Fin n} (hij : i ≠ j)
    (hg : 0 < Nat.gcd (s i) (s j)) : Diagonal H (pairStep s i j) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨u,v,a,b,huv,ha,hb,hl,hl'⟩ := pair_coefficients hg
  let E : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := LinearEquiv.ofLinear (pairMap i j u v b (-a)) (pairMap i j a v b (-u))
    (pair_inverse i j hij a v u b (by rw [mul_comm a,huv])) (pair_inverse i j hij u v a b huv)
  refine ⟨e.trans E, ?_⟩
  intro x
  rw [he, LinearEquiv.trans_apply]
  constructor
  · intro hx k
    obtain ⟨m,hm⟩ := hx i
    obtain ⟨l,hℓ⟩ := hx j
    change _ ∣ pairMap i j u v b (-a) (e x) k
    rw [pairMap_apply, pairStep]
    by_cases hki : k = i
    · subst k
      rw [if_pos rfl,if_pos rfl,hm,hℓ]
      refine ⟨u*a*m + v*b*l, ?_⟩
      rw [ha,hb]
      ring
    · by_cases hkj : k = j
      · subst k
        rw [if_neg hij.symm,if_pos rfl,if_neg hij.symm,if_pos rfl,hm,hℓ,neg_mul,
          ← mul_assoc, ← mul_assoc a, ← hl, ← hl']
        exact dvd_add (dvd_mul_right _ _) (dvd_neg.mpr (dvd_mul_right _ _))
      · rw [if_neg hki,if_neg hkj,if_neg hki,if_neg hkj]
        exact hx k
  · intro hx k
    let y := E (e x)
    have hi : (Nat.gcd (s i) (s j) : ℤ) ∣ y i := by simpa only [pairStep,if_true] using hx i
    have hj : (Nat.lcm (s i) (s j) : ℤ) ∣ y j := by
      simpa only [pairStep,if_neg hij.symm,if_true] using hx j
    have he' : pairMap i j a v b (-u) y = e x := E.symm_apply_apply _
    rw [← he',pairMap_apply]
    obtain ⟨m,hm⟩ := hi
    by_cases hki : k = i
    · subst k
      rw [if_pos rfl,hm,← mul_assoc, mul_comm a, ← ha]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right
        (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)) hj) _)
    · by_cases hkj : k = j
      · subst k
        rw [if_neg hij.symm,if_pos rfl,hm,← mul_assoc,mul_comm b, ← hb]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right
          (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)) hj) _)
      · rw [if_neg hki,if_neg hkj]
        simpa only [pairStep,if_neg hki,if_neg hkj] using hx k

private def OrderedBefore (k : ℕ) (s : Fin n → ℕ) : Prop :=
  ∀ i j, i.val < k → i ≤ j → s i ∣ s j

private theorem ordered_pair {k : ℕ} (h : OrderedBefore k s) {i j : Fin n}
    (hi : k ≤ i.val) (hij : i ≤ j) : OrderedBefore k (pairStep s i j) := by
  intro a b ha hab
  have hai : a < i := Nat.lt_of_lt_of_le ha hi
  have haj := lt_of_lt_of_le hai hij
  rw [pairStep, if_neg hai.ne, if_neg haj.ne, pairStep]
  split
  · exact Nat.dvd_gcd (h a i ha hai.le) (h a j ha haj.le)
  · split
    · exact dvd_trans (h a i ha hai.le) (Nat.dvd_lcm_left _ _)
    · exact h a b ha hab

/-- Successively minimize the next positive diagonal entry. If it failed to
divide a later entry, a gcd/lcm operation would strictly decrease it. -/
private theorem ordered_exists (h : Diagonal H s) (k : ℕ) :
    ∃ t : Fin n → ℕ, Diagonal H t ∧ OrderedBefore k t := by
  classical
  induction k with
  | zero => exact ⟨s,h,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨u,hu,hord⟩ := ih
    by_cases hk : k < n
    · let i : Fin n := ⟨k,hk⟩
      let R := fun a : ℕ => ∃ t : Fin n → ℕ, Diagonal H t ∧ OrderedBefore k t ∧
        t i = a ∧ 0 < a
      have next : ∃ t : Fin n → ℕ, Diagonal H t ∧ OrderedBefore k t ∧
          ∀ j, i ≤ j → t i ∣ t j := by
        by_cases hr : ∃ a, R a
        · obtain ⟨t,ht,ho,he,hp⟩ := Nat.find_spec hr
          refine ⟨t,ht,ho,?_⟩
          intro j hij
          by_cases hij' : i = j
          · rw [hij']
          have hp' : 0 < t i := he.symm ▸ hp
          have hg := Nat.gcd_pos_of_pos_left (t j) hp'
          have hmin := Nat.find_min' hr (m := Nat.gcd (t i) (t j))
            ⟨pairStep t i j, ht.pair hij' hg, ordered_pair ho le_rfl hij,
              by rw [pairStep,if_pos rfl],hg⟩
          exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left _ hp') (he ▸ hmin))
        · refine ⟨u,hu,hord,?_⟩
          intro j hij
          by_cases he : i = j
          · rw [he]
          by_cases hz : u j = 0
          · rw [hz]; exact dvd_zero _
          have hg := Nat.gcd_pos_of_pos_right (u i) (Nat.pos_of_ne_zero hz)
          exact (hr ⟨_, pairStep u i j, hu.pair he hg, ordered_pair hord le_rfl hij,
            by rw [pairStep,if_pos rfl], hg⟩).elim
      obtain ⟨t,ht,ho,hnext⟩ := next
      refine ⟨t,ht,?_⟩
      intro a b ha hab
      rcases (Nat.lt_succ_iff.mp ha).eq_or_lt with e|e
      · have he : a = i := Fin.ext e
        subst a
        exact hnext b hab
      · exact ho _ _ e hab
    · exact ⟨u,hu,fun a b _ hab => hord a b (by omega) hab⟩

theorem smith_exists [Module.Free ℤ A] [Module.Finite ℤ A] (T : Module.End ℤ A) :
    ∃ s : Fin (finrank ℤ A) → ℕ, Smith T s := by
  obtain ⟨_,h⟩ := diagonal_exists (LinearMap.range T)
  obtain ⟨s,hs,hc⟩ := ordered_exists h (finrank ℤ A)
  exact ⟨s,hs,fun i j hij => hc i j i.isLt hij⟩

/-- Multiplication by the individual diagonal entries. -/
def diagonalMap (s : Fin n → ℕ) : Module.End ℤ (Fin n → ℤ) :=
  LinearMap.pi fun i => (s i : ℤ) • LinearMap.proj i

@[simp] theorem diagonalMap_apply (s : Fin n → ℕ) (x : Fin n → ℤ) (i : Fin n) :
    diagonalMap s x i = (s i : ℤ) * x i := rfl

theorem range_diagonalMap (s : Fin n → ℕ) (x : Fin n → ℤ) :
    x ∈ LinearMap.range (diagonalMap s) ↔ ∀ i, (s i : ℤ) ∣ x i := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact dvd_mul_right _ _
  · intro hx
    choose y hy using hx
    exact ⟨y, (funext hy).symm⟩

theorem Diagonal.diagonalMap (s : Fin n → ℕ) :
    Diagonal (LinearMap.range (Critical.diagonalMap s)) s :=
  ⟨LinearEquiv.refl _ _,range_diagonalMap _⟩

theorem DivChain.smith (h : DivChain s) : Smith (diagonalMap s) s :=
  ⟨Diagonal.diagonalMap _,h⟩

/-- A choice of coordinates on the domain, first by the kernel and then
by a section of the image. -/
theorem ker_split {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (hf : Function.Surjective f) [Module.Free ℤ B] :
    ∃ e : (LinearMap.ker f × B) ≃ₗ[ℤ] A, ∀ x, f (e x) = x.2 := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let j := (LinearMap.ker f).subtype.coprod g
  have he : ∀ x, f (j x) = x.2 := by
    rintro ⟨x,y⟩
    change f (x.val + g y) = y
    rw [map_add, LinearMap.mem_ker.mp x.property, zero_add]
    exact LinearMap.congr_fun hg y
  have hi : Function.Injective j := by
    intro x y h
    have h₂ : x.2 = y.2 := by rw [← he x,← he y,h]
    rw [LinearMap.coprod_apply,LinearMap.coprod_apply,h₂] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) h₂
  have hs : Function.Surjective j := by
    intro y
    have h : y - g (f y) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,map_sub,show f (g (f y)) = f y from LinearMap.congr_fun hg _,sub_self]
    exact ⟨(⟨_,h⟩, f y), sub_add_cancel _ _⟩
  exact ⟨LinearEquiv.ofBijective j ⟨hi,hs⟩,he⟩

theorem aligned_domains {A B Y : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Y]
    [Module.Free ℤ A] [Module.Finite ℤ A] [Module.Free ℤ B] [Module.Finite ℤ B]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (f : A →ₗ[ℤ] Y) (g : B →ₗ[ℤ] Y)
    (hr : finrank ℤ A = finrank ℤ B) (h : LinearMap.range f = LinearMap.range g) :
    ∃ e : A ≃ₗ[ℤ] B, ∀ x, g (e x) = f x := by
  let f' := f.codRestrict (LinearMap.range g) (fun x => h ▸ LinearMap.mem_range_self f x)
  have hs : Function.Surjective f' := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := (show y ∈ LinearMap.range f from h.symm ▸ hy)
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨u,hu⟩ := ker_split f' hs
  obtain ⟨v,hv⟩ := ker_split g.rangeRestrict (LinearMap.range_eq_top.mp g.range_rangeRestrict)
  have hk : finrank ℤ (LinearMap.ker f') = finrank ℤ (LinearMap.ker g.rangeRestrict) := by
    rw [show LinearMap.ker f' = LinearMap.ker f from LinearMap.ker_codRestrict ..,
      LinearMap.ker_rangeRestrict]
    have ht := rank_nullity f
    rw [h,hr] at ht
    exact Nat.add_left_cancel (ht.trans (rank_nullity g).symm)
  let k := LinearEquiv.ofFinrankEq _ _ hk
  let l := k.prodCongr (LinearEquiv.refl ℤ (LinearMap.range g))
  refine ⟨u.symm.trans (l.trans v), ?_⟩
  intro x
  have hx := hu (u.symm x)
  rw [LinearEquiv.apply_symm_apply] at hx
  exact congrArg Subtype.val ((hv (l (u.symm x))).trans hx.symm)

/-- A Smith presentation really is a diagonal matrix after two integral
basis changes, on the domain and the codomain. -/
theorem Smith.bases [Module.Free ℤ A] [Module.Finite ℤ A]
    {T : Module.End ℤ A} (h : Smith T s) :
    ∃ e f : A ≃ₗ[ℤ] (Fin n → ℤ), ∀ x i, e (T x) i = (s i : ℤ) * f x i := by
  have hr := h.diagonal.rank
  obtain ⟨e,he⟩ := h.diagonal
  have hs : LinearMap.range (e.toLinearMap.comp T) = LinearMap.range (diagonalMap s) := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [range_diagonalMap, ← he]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,e.injective hz⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z,rfl⟩
  obtain ⟨f,hf⟩ := aligned_domains _ _ (by rw [hr,finrank_pi,Fintype.card_fin]) hs
  exact ⟨e,f,fun x i => congrFun (hf x).symm i⟩

/-- Coordinate-free divisibility of every matrix entry. -/
def DivisibleMap (d : ℕ) (T : Module.End ℤ A) : Prop :=
  ∀ x, ∃ y, T x = (d : ℤ) • y

theorem Smith.dvd_first {T : Module.End ℤ A} (h : Smith T s) (hn : 0 < n) (d : ℕ) :
    d ∣ s ⟨0,hn⟩ ↔ DivisibleMap d T := by
  let o : Fin n := ⟨0,hn⟩
  obtain ⟨e,he⟩ := h.diagonal
  constructor
  · intro hd x
    have hx := (he (T x)).mp ⟨x,rfl⟩
    have hh : ∀ i, (d : ℤ) ∣ e (T x) i := fun i => dvd_trans
      (Int.natCast_dvd_natCast.mpr (dvd_trans hd (h.chain o i (Nat.zero_le _)))) (hx i)
    choose y hy using hh
    exact ⟨e.symm y,e.injective (by rw [map_smul,LinearEquiv.apply_symm_apply]; exact funext hy)⟩
  · intro hd
    let z : Fin n → ℤ := fun i => s i
    have hz : e.symm z ∈ LinearMap.range T := by
      rw [he, LinearEquiv.apply_symm_apply]
      exact fun i => dvd_refl _
    obtain ⟨x,hx⟩ := hz
    obtain ⟨y,hy⟩ := hd x
    have heq := congrArg e (hx.symm.trans hy)
    rw [LinearEquiv.apply_symm_apply,map_smul] at heq
    exact Int.natCast_dvd_natCast.mp ⟨e y o,congrFun heq o⟩

/-- Ordered diagonal coordinates of any subgroup of a finite free lattice.
This includes images of rectangular integer matrices. -/
theorem chain_exists [Module.Free ℤ A] [Module.Finite ℤ A] (H : Submodule ℤ A) :
    ∃ s : Fin (finrank ℤ A) → ℕ, Diagonal H s ∧ DivChain s := by
  obtain ⟨_,h⟩ := diagonal_exists H
  obtain ⟨s,hs,hc⟩ := ordered_exists h (finrank ℤ A)
  exact ⟨s,hs,fun i j hij => hc i j i.isLt hij⟩

end Critical
