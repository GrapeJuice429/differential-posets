import DesignSixPositive
import DesignSixNegative

/-!
# Three decompositions for the ordinary pair and the two triples

A single positive modulus works throughout. No general theorem on
dense graph decomposition is assumed.
-/
namespace TorsionRealization.Design
open Six
open scoped Classical
noncomputable section

theorem six_inputs (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℕ, 0 < L ∧ ∀ x : ℕ, 0 < x → L ∣ x → SixInput d x := by
  haveI : Nonempty (Pos d) := ⟨.inl (⟨0,by omega⟩,⟨0,by omega⟩)⟩
  haveI : Nonempty (Patch d) := ⟨(.inr ⟨0,by omega⟩,⟨0,by omega⟩)⟩
  obtain ⟨a,ha,plain⟩ := inputs d hd
  obtain ⟨b,hb,pos⟩ := full_progression hd islands_sep islands_sym (islands_degree hd)
  obtain ⟨c,hc,neg⟩ := full_progression (R := gaps d) hd (fun _ _ h => h.1)
    (cross_sym _) (gaps_degree hd)
  refine ⟨2*a*(b*c),by positivity,?_⟩
  intro x hx k
  have hp : 0 < 3*x := by omega
  have bc : b*c ∣ 3*x := dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans k) _
  refine ⟨?_,positive (pos _ hp ((dvd_mul_right _ _).trans bc)),
    minus hd (neg _ hp ((dvd_mul_left _ _).trans bc))⟩
  obtain ⟨m,e⟩ := ((dvd_mul_right _ _).trans k : 2*a ∣ x)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (e ▸ hx)
  rw [e,show 3 * (2*a*m) = 2 * (3*a*m) by ring]
  exact (plain _ (by positivity) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).plain

end
end TorsionRealization.Design
