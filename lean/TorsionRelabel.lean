import TorsionTransfer

/-! # Relabeling the presentation, including its named generators -/
namespace TorsionRealization.Reindex
open Matrix
noncomputable section

variable {V B V' B' : Type} [Fintype V] [Fintype B] [Fintype V'] [Fintype B']
  {C : Matrix B V ℤ} {C' : Matrix B' V' ℤ}
  (f : B ≃ B') (e : V ≃ V') (h : ∀ i j, C' (f i) (e j) = C i j)

include h

omit [Fintype B] [Fintype B'] in
lemma rel {A : Type*} [AddCommGroup A] {a : V → A} (ha : Presentation.Rel C a) :
    Presentation.Rel C' (a ∘ e.symm) := by
  intro b
  obtain ⟨i,rfl⟩ := f.surjective b
  rw [← e.sum_comp (fun j => C' (f i) j • (a ∘ e.symm) j)]
  simpa only [Function.comp_apply, e.symm_apply_apply, h] using ha i

variable [DecidableEq V] [DecidableEq V']

def pullGenerators : Cok C'ᵀ →+ Cok Cᵀ :=
  Presentation.lift C' (rel f e h (Presentation.canonical C))

lemma pull_cls (j) :
    pullGenerators f e h (cls C' (e j)) = cls C j := by
  rw [pullGenerators, Presentation.lift_cls,Function.comp_apply, e.symm_apply_apply]

theorem generators :
    ∃ g : Cok C'ᵀ ≃+ Cok Cᵀ, ∀ j, g (cls C' (e j)) = cls C j := by
  have rev : ∀ i j, C (f.symm i) (e.symm j) = C' i j := by
    intro i j
    rw [← h, f.apply_symm_apply, e.apply_symm_apply]
  let g := pullGenerators f e h
  let k := pullGenerators f.symm e.symm rev
  have forward (j) : g (cls C' (e j)) = cls C j := pull_cls f e h j
  have back (j) : k (cls C j) = cls C' (e j) := by
    simpa only [e.symm_apply_apply] using pull_cls f.symm e.symm rev (e j)
  have kg : k.comp g = AddMonoidHom.id _ := by
    apply Presentation.ext C'
    intro j
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [AddMonoidHom.comp_apply, forward, back, AddMonoidHom.id_apply]
  have gk : g.comp k = AddMonoidHom.id _ := by
    apply Presentation.ext C
    intro j
    rw [AddMonoidHom.comp_apply,back,forward,AddMonoidHom.id_apply]
  have li : Function.LeftInverse k g := fun x => DFunLike.congr_fun kg x
  have ri : Function.RightInverse k g := fun x => DFunLike.congr_fun gk x
  exact ⟨AddEquiv.ofBijective g ⟨li.injective,ri.surjective⟩,forward⟩

end
end TorsionRealization.Reindex
