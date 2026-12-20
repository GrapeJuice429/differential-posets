import DesignTools
import DesignGDDCode

/-!
# Group-divisible designs and inflation

A uniform group-divisible design decomposes the complete multipartite
graph into cliques. An array with unique pair interpolation yields such
a design. Inflating each vertex by an independent set and filling the old
blocks gives a larger design.
-/

noncomputable section
namespace TorsionRealization.Design.GDD
open Finset
open scoped Classical

variable {I A J : Type} {d m g t : ℕ}

/-- Two vertices are in different groups. -/
def across (I A : Type) (x y : I × A) : Prop := x.1 ≠ y.1

/-- A design on `m` groups of `g` vertices with all blocks of size `d`. -/
def Uniform (d m g : ℕ) := Has d (across (Fin m) (Fin g))

theorem of_card [Fintype I] [Fintype A] (hi : Fintype.card I = m) (ha : Fintype.card A = g)
    (h : Has d (across I A)) : Uniform d m g := by
  let e := Fintype.equivFinOfCardEq hi
  let f := Fintype.equivFinOfCardEq ha
  exact h.transfer (e.prodCongr f) (fun _ _ => e.injective.ne_iff.symm)

theorem Uniform.on [Fintype I] [Fintype A] (h : Uniform d m g)
    (hi : Fintype.card I = m) (ha : Fintype.card A = g) : Has d (across I A) := by
  let e := (Fintype.equivFinOfCardEq hi).symm
  let f := (Fintype.equivFinOfCardEq ha).symm
  exact Has.transfer h (e.prodCongr f) (fun _ _ => e.injective.ne_iff.symm)

/-- The block indexed by `u` selects one point in each group of `B u`. -/
theorem arrays [Fintype J] (B : J → Finset I) (r : J → I → A)
    (size : ∀ u, (B u).card = d)
    (interp : ∀ i j, i ≠ j → ∀ x y : A, ∃! u,
      i ∈ B u ∧ j ∈ B u ∧ r u i = x ∧ r u j = y) :
    Has d (across I A) := by
  let S := fun u => (B u).image (fun i => (i,r u i))
  have mem : ∀ u (i : I) (x : A), (i,x) ∈ S u ↔ i ∈ B u ∧ r u i = x := by
    intro u i x
    simp [S]
  have diff : ∀ u i j x y, (i,x) ≠ (j,y) → (i,x) ∈ S u → (j,y) ∈ S u → i ≠ j := by
    intro u i j x y h hx hy e
    subst j
    exact h (Prod.ext rfl (((mem _ _ _).mp hx).2.symm.trans ((mem _ _ _).mp hy).2))
  refine ⟨univ.image S,⟨?_,?_⟩,?_⟩
  · intro b hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    exact (card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)).trans (size u)
  · rintro ⟨i,x⟩ ⟨j,y⟩ h b c hb hc hx hy hx' hy'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    obtain ⟨v,_,rfl⟩ := mem_image.mp hc
    apply congrArg S
    apply (interp i j (diff _ _ _ _ _ h hx hy) x y).unique
    · exact ⟨((mem _ _ _).mp hx).1,((mem _ _ _).mp hy).1,
        ((mem _ _ _).mp hx).2,((mem _ _ _).mp hy).2⟩
    · exact ⟨((mem _ _ _).mp hx').1,((mem _ _ _).mp hy').1,
        ((mem _ _ _).mp hx').2,((mem _ _ _).mp hy').2⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    constructor
    · rintro ⟨h,b,hb,hx,hy⟩
      obtain ⟨u,_,rfl⟩ := mem_image.mp hb
      exact diff _ _ _ _ _ h hx hy
    · intro h
      obtain ⟨u,⟨hi,hj,hx,hy⟩,_⟩ := interp i j h x y
      exact ⟨fun he => h (congrArg Prod.fst he),S u,mem_image_of_mem _ (mem_univ _),
        (mem _ _ _).mpr ⟨hi,hx⟩,(mem _ _ _).mpr ⟨hj,hy⟩⟩

/-- A transversal design on `d` groups from two-column interpolation. -/
theorem transversal (d : ℕ) (hg : 0 < g) (hd : factor d ∣ g) : Uniform d d g := by
  obtain ⟨A,f,_,ha,⟨C⟩⟩ := alphabet (Fin d) 2 hg (by simpa using hd)
  exact of_card (Fintype.card_fin d) ha
    (arrays (fun _ => univ) C.run (fun _ => Finset.card_fin d)
      (fun _ _ h x y => by simpa using C.pair h x y))

/-- A filled block on a subset of the group indices. -/
theorem fill_one (S : Finset I) (g : ℕ) (h : Uniform d S.card g) :
    Has d (fun x y : I × Fin g => x.1 ≠ y.1 ∧ x.1 ∈ S ∧ y.1 ∈ S) := by
  let e : S × Fin g ↪ I × Fin g := ⟨fun x => (x.1.val,x.2),by
    intro x y he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (@Prod.snd I (Fin g)) he)⟩
  apply ((h.on (Fintype.card_coe S) (Fintype.card_fin g)).embed e).mono_eq
  rintro ⟨i,x⟩ ⟨j,y⟩
  constructor
  · rintro ⟨⟨i,x⟩,⟨j,y⟩,he,hf,hij⟩
    cases he
    cases hf
    exact ⟨fun h => hij (Subtype.ext h),i.property,j.property⟩
  · rintro ⟨h,hi,hj⟩
    exact ⟨(⟨i,hi⟩,x),(⟨j,hj⟩,y),rfl,rfl,fun he => h (congrArg Subtype.val he)⟩

/-- The weighted construction in the constant-weight case. -/
theorem fill [Fintype I] [Fintype J] (B : J → Finset I)
    (pairs : ∀ i j, i ≠ j → ∃! u, i ∈ B u ∧ j ∈ B u)
    (h : ∀ u, Uniform d (B u).card g) :
    Uniform d (Fintype.card I) g := by
  apply of_card rfl (Fintype.card_fin g)
  have hc := Has.collect (fun u => fill_one _ _ (h u)) (fun _ _ x y hx hy =>
    (pairs x.1 y.1 hx.1).unique hx.2 hy.2)
  apply hc.mono_eq
  intro x y
  exact ⟨fun ⟨_,h⟩ => h.1,fun h => (pairs _ _ h).exists.imp (fun _ hu => ⟨h,hu⟩)⟩

theorem Uniform.mul (h : Uniform d m g) (ht : Uniform d d t) : Uniform d m (g*t) := by
  obtain ⟨F,hF,hS⟩ := h
  have hs := fun b : F => fill_one b.val t (show Uniform d b.val.card t from
    (hF.size b.val b.property).symm ▸ ht)
  have hc := Has.collect hs (fun i j x y hx hy => Subtype.ext
    (hF.linear hx.1 i.property j.property hx.2.1 hx.2.2 hy.2.1 hy.2.2))
  apply of_card (Fintype.card_fin m) (show Fintype.card (Fin g × Fin t) = g*t by simp)
  apply hc.transfer (Equiv.prodAssoc _ _ _)
  intro x y
  change _ ↔ across (Fin m) (Fin g) x.1 y.1
  rw [← hS]
  constructor
  · rintro ⟨b,h,hx,hy⟩
    exact ⟨h,_,b.property,hx,hy⟩
  · rintro ⟨h,b,hb,hx,hy⟩
    exact ⟨⟨b,hb⟩,h,hx,hy⟩

end TorsionRealization.Design.GDD
