import BlocksGlue

/-!
# Permuting slots at one star

The relabeling fixes all outside vertices and all vertices outside the
star. It preserves the number of occurrences at *each* vertex, not just
the size of the block family.
-/
namespace TorsionRealization
open Finset
open scoped Classical
noncomputable section

variable {V A : Type} [AddCommGroup A] {r : ℕ}
  {S : Finset V} {a b : V → A} {F : Finset (Finset V)}

structure Move (S : Finset V) (a b : V → A) where
  perm : Equiv.Perm V
  off : ∀ v ∉ S, perm v = v
  fixed : ∀ v ∈ S, a v = 0 → perm v = v
  act : ∀ v ∈ S, b (perm v) = a v

namespace Move
variable (u : Move S a b)

theorem matching [Fintype A] (S : Finset V) (a b : V → A)
    (hz : ∀ v ∈ S, b v = 0 ↔ a v = 0)
    (count : ∀ x, x ≠ 0 → hits (fun v : S => a v = x) = hits (fun v : S => b v = x)) :
    Nonempty (Move S a b) := by
  let T := S.filter (fun v => a v ≠ 0)
  have eq (f : V → A) (h : ∀ v ∈ S, f v = 0 ↔ a v = 0) (x : A) (hx : x ≠ 0) :
      hits (fun v : T => f v = x) = hits (fun v : S => f v = x) := by
    rw [hits.sub T (fun v => f v = x),hits.sub S (fun v => f v = x)]
    congr 1
    ext v
    simp only [T,mem_filter,and_assoc]
    exact ⟨fun k => ⟨k.1,k.2.2⟩,fun k =>
      ⟨k.1,fun e => hx (k.2.symm.trans ((h v k.1).mpr e)),k.2⟩⟩
  obtain ⟨φ,hφ⟩ := match_labels (fun i : T => a i) (fun i : T => b i) rfl
    (fun x hx => by rw [eq a (fun _ _ => Iff.rfl) x hx,eq b hz x hx,count x hx])
  let σ := Equiv.Perm.ofSubtype φ
  have fixed (v) (hv : v ∉ T) : σ v = v :=
    Equiv.Perm.ofSubtype_apply_of_not_mem φ hv
  refine ⟨⟨σ,fun v hv => fixed v (by simp [T,hv]),fun v _ ha => fixed v (by simp [T,ha]),?_⟩⟩
  intro v hv
  by_cases h : a v = 0
  · rw [fixed v (by simp [T,h]),(hz _ hv).mpr h,h]
  have e : v ∈ T := mem_filter.mpr ⟨hv,h⟩
  exact (congrArg b (Equiv.Perm.ofSubtype_apply_of_mem φ e)).trans (hφ ⟨v,e⟩)

lemma perm_mem (v) : u.perm v ∈ S ↔ v ∈ S := by
  constructor
  · intro h
    by_contra hn
    rw [u.off v hn] at h
    contradiction
  intro h
  by_contra hn
  exact hn ((u.perm.injective (u.off _ hn)).symm ▸ h)

lemma chart : Chart S S u.perm := by
  refine ⟨u.perm.injective.injOn,?_⟩
  ext v
  obtain ⟨w,rfl⟩ := u.perm.surjective v
  rw [u.perm_mem]
  refine ⟨fun h => ?_,mem_image_of_mem _⟩
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  exact u.perm.injective e ▸ hx

theorem move (h : Core.Local r S a F) : Core.Local r S b (rename u.perm F) := by
  refine ⟨u.chart.move h.pp,?_,?_,?_,?_⟩
  · intro v hv hne
    obtain ⟨w,hw,rfl⟩ := u.chart.cover hv
    rw [h.pp.reps_map u.chart.inj hw]
    exact h.sat w hw (fun e => hne ((u.act _ hw).trans e))
  · intro v hv hz
    obtain ⟨w,hw,rfl⟩ := u.chart.cover hv
    rw [h.pp.reps_map u.chart.inj hw]
    exact h.low w hw ((u.act _ hw).symm.trans hz)
  · apply (h.pp.sum_rename u.chart.inj b).mpr
    exact (h.pp.valid_congr (f := b ∘ u.perm) (g := a) u.act).mpr h.valid
  · intro G _ f hf hz
    obtain ⟨g,hg⟩ := h.universal (f ∘ u.perm) ((h.pp.sum_rename u.chart.inj f).mp hf)
      (fun v hv e => hz _ (u.chart.inside hv) ((u.act v hv).trans e))
    refine ⟨g,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := u.chart.cover hv
    rw [u.act w hw]
    exact hg w hw

theorem unchanged (h : Core.Local r S a F) (v : V) : reps (rename u.perm F) v = reps F v := by
  by_cases hv : v ∈ S
  · by_cases ha : a v = 0
    · have e := h.pp.reps_map u.chart.inj hv
      rwa [u.fixed v hv ha] at e
    have ne : b v ≠ 0 := by
      obtain ⟨w,hw,e⟩ := u.chart.cover hv
      intro hz
      have ha' : a w = 0 := (u.act _ hw).symm.trans ((congrArg b e).trans hz)
      exact ha (((u.fixed _ hw ha').symm.trans e) ▸ ha')
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (((u.move h).sat v hv ne).trans (h.sat v hv ha).symm)
  rw [(u.move h).pp.off hv,h.pp.off hv]

end Move
end
end TorsionRealization
