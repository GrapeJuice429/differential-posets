import WiringResidues
import WiringRange
import SpreadFlexible

/-!
# The prescribed common parameter

The core uses t = 6m+1 indices. We allow either the shifted construction
of §2 or the version that trims the zero class. Only the projected labels
need to be killed by d. In particular d can be chosen independently of
the auxiliary group.
-/
namespace TorsionRealization.Wiring
open Finset Round
open scoped Classical
noncomputable section

variable {A : Type} [AddCommGroup A] [Fintype A]

def CoreStars (A : Type) [AddCommGroup A] [Fintype A] : Prop :=
  ∀ m : ℕ, Fintype.card A ≤ 6*m → ∀ {V : Type} (T : Finset V) (a : V → A),
    T.card = Fintype.card A * (6*m) + 1 →
    (∀ b, b ≠ 0 → hits (fun v : T => a v = b) = 6*m+1) →
    ∃ G, Core.Local (Fintype.card A * (6*m)) T a G

lemma shifted {k : ℕ} (ha : 3 ≤ Fintype.card A)
    (e : Direct.Two A ≃+ (Fin (2*k) → ZMod 2)) : CoreStars A := by
  intro m hm V T a size count
  obtain ⟨G,l,_⟩ := Core.Lines.six_star e ha m hm size count
  exact ⟨G,l⟩

lemma trimmed (ha : 3 ≤ Fintype.card A) (total : (∑ a : A, a) = 0) : CoreStars A := by
  intro m hm V T a size count
  obtain ⟨X,_,hx,⟨sts⟩⟩ := Skolem.exists_of_six m (by omega)
  obtain ⟨O,_,eq⟩ := exists_subset_card_eq (s := (univ : Finset X))
    (n := Fintype.card X + 1 - Fintype.card A) (by rw [card_univ]; omega)
  let R : Core.Model (Fintype.card A * (6*m)) A X :=
    ⟨sts.rule,O,ha,total,by omega,by omega,by rw [hx,Nat.add_sub_cancel]⟩
  exact R.realize size (fun b nz => (count b nz).trans hx.symm)

variable {N d : ℕ} {S H ι : Type} [Fintype S] [AddCommGroup H]
  {orders : ι → ℕ} {e : H ≃+ ((i : ι) → ZMod (orders i))}
  {M : Matrix ι ι ℤ} (P : Prescription H orders e N M A S)

/-- A common layout with integral lifts on all vertices. -/
def Labeled (r : ℕ) (A : Type) [AddCommGroup A] {ι : Type}
    (orders : ι → ℕ) (e : A ≃+ ((i : ι) → ZMod (orders i))) (N : ℕ)
    (M : Matrix ι ι ℤ) : Prop :=
  ∃ (c : Common r A) (w : c.V → ι → ℤ),
    (∀ v i, (w v i : ZMod (orders i)) = e (c.tag v) i) ∧
    ∀ i j, (∑ v, w v i * w v j) ≡ M i j [ZMOD (N:ℤ)^2]

lemma fixed_size (m u y : ℕ) (core : CoreStars A) (hd : 8 ≤ d) (kill : ∀ a : H, d • a = 0)
    (eq : 2*d*u = Fintype.card A * (6*m))
    (hu : Fintype.card A + Fintype.card (Site P.req) + 4 ≤ u)
    (hm : Fintype.card A + Fintype.card (Site P.req) + 4 ≤ m)
    (hy : 3*y = (d-1)*u) (dv : N^2 ∣ 3*y)
    (hi : Design.SixInput d y) :
    Labeled (2*d*u) H orders e N M := by
  have ha := P.large
  obtain ⟨n,hn,hc,hw,ht,hb⟩ := room ha hd (even_sites P.req) hy hu hm eq
  haveI : NeZero n := ⟨by rw [Nat.odd_iff] at hn; omega⟩
  let B : Shape P.req n (2*d*u) :=
    ⟨by omega,by rw [Fintype.card_option,ZMod.card]; exact hc,hn⟩
  let b : Batches n (6*m+1) A := Batches.consecutive (by omega) hb
  obtain ⟨D⟩ := supply P.req b hn ht hw
  have build (p : Point n) : ∃ G, Core.Local (2*d*u) (B.base.star (.inl p)) D.label G := by
    have size := B.base.size (.inl p)
    have ht' := core m (by omega) _ D.label (size.trans (congrArg (·+1) eq))
      (D.ordinary hn p)
    rw [← eq] at ht'
    exact ht'
  obtain ⟨F,h⟩ := sheets D B build hd (by omega) hy hi
  exact ⟨h.common P.map P.onto kill ha (by omega),P.w ∘ D.label,fun _ _ => P.lifts _ _,
    residue P D hn dv⟩

include P in
theorem common_labels (d : ℕ) (core : CoreStars A)
    (hd : 8 ≤ d) (kill : ∀ a : H, d • a = 0) :
    ∃ B : ℕ, ∀ r : ℕ, B ≤ r → modulus (Fintype.card A) d N ∣ r → Labeled r H orders e N M := by
  obtain ⟨B,win⟩ := prescribed_range _ (Fintype.card (Site P.req)) d N P.large hd
  refine ⟨B,?_⟩
  intro r hr dv
  obtain ⟨m,u,y,rfl,eq,hu,hm,hy,k,hi⟩ := win r hr dv
  exact fixed_size P m u y core hd kill eq hu hm hy k hi

end
end TorsionRealization.Wiring
