import WiringIntersections
import MarkedInput

/-!
# Replication of vertices in the modified stars

Group sizes are computed before any labels or quotients are selected.
-/
namespace TorsionRealization.Wiring
open Finset Graph
open scoped Classical
noncomputable section
variable {P S U A : Type} (κ : U → S) [Fintype P] [Fintype U] [Fintype S]
  (onto : Function.Surjective κ) {r : ℕ} (hr : 0 < r)
  (card : Fintype.card P + Fintype.card U = r)

lemma edge_degree (p q : P) : (plan κ onto hr card).deg (.inl (edge p q)) =
    ({p,q} : Finset P).card := by
  change hits (fun i => Sum.inl (edge p q) ∈ star κ i) = _
  rw [hits.plus,hits.eq_zero.mpr (fun u => left_out κ),add_zero]
  rw [hits.congr (q := fun x => x ∈ ({p,q} : Finset P)) (by intro x; simp),hits.member]

lemma tip_degree (p : P) : (plan κ onto hr card).deg (.inl (tip p)) = 1 := by
  change hits (fun i => Sum.inl (tip p) ∈ star κ i) = _
  rw [hits.plus,hits.eq_zero.mpr (fun u => left_out κ),add_zero,hits.eq_one]
  exact ⟨p,by simp,by intro x h; simpa using h⟩

lemma cross_degree (p : P) (u : U) :
    (plan κ onto hr card).deg (.inr (.inl (p,u))) = 2 := by
  change hits (fun i => Sum.inr (.inl (p,u)) ∈ star κ i) = _
  rw [hits.plus]
  exact congrArg₂ (· + ·) (hits.eq_one.mpr ⟨p,by simp,by intro x h; simpa using h⟩)
    (hits.eq_one.mpr ⟨u,by simp,by intro x h; simpa using h⟩)

lemma hub_degree (s : S) : (plan κ onto hr card).deg (.inr (.inr (.inl s))) =
    hits (fun u => s = κ u) := by
  change hits (fun i : P ⊕ U => Sum.inr (.inr (.inl s)) ∈ star κ i) = _
  rw [hits.plus,hits.eq_zero.mpr (fun p => right_out κ),zero_add]
  exact hits.congr fun _ => hub_mem κ

lemma link_degree (l : Link κ) : (plan κ onto hr card).deg (.inr (.inr (.inr l))) ≤ 2 := by
  obtain ⟨u,v,rfl⟩ := split_link κ l
  change hits (fun i : P ⊕ U => Sum.inr (.inr (.inr (link κ u v))) ∈ star κ i) ≤ _
  rw [hits.plus,hits.eq_zero.mpr (fun p => right_out κ),zero_add]
  by_cases e : κ u = κ v
  · rw [hits.congr (q := fun x => x ∈ ({u} : Finset U)) (by intro x; simp [e]),hits.member]
    simp
  have ne : u ≠ v := fun h => e (congrArg κ h)
  rw [hits.congr (q := fun x => x ∈ ({u,v} : Finset U)) (by intro x; simp [e]),
    hits.member,card_pair ne]

variable [AddCommGroup A] (Q : Requests A S)

def pairs (s : S) : ℕ := if Q.exceptional s then 3 else 1
abbrev Ticket := (s : S) × Fin (pairs Q s)
abbrev Site := Ticket Q × Bool

/- Each ordinary job uses two singleton classes. Each exceptional job
uses three tickets. Its two ends give two groups of three points. -/
def group (x : Site Q) : S × Bool := (x.1.1,x.2)

omit [Fintype S] in
lemma onto_group : Function.Surjective (group Q) :=
  fun s => ⟨(⟨s.1,⟨0,by simp [pairs]; split <;> decide⟩⟩,s.2),rfl⟩

lemma size_group (s : S × Bool) :
    hits (fun x => s = group Q x) = if Q.exceptional s.1 then 3 else 1 := by
  let mark (t : Ticket Q) := s.1 = t.1
  have h : hits mark = pairs Q s.1 := by
    rw [hits.sigma]
    refine Eq.trans ?_ (Fintype.sum_ite_eq s.1 (pairs Q))
    refine sum_congr rfl fun i _ => ?_
    by_cases e : s.1 = i
    · rw [if_pos e,hits.all _ (fun _ => e),Fintype.card_fin]
    rw [if_neg e,hits.eq_zero]
    exact fun _ => e
  change _ = pairs Q s.1
  rw [← h]
  unfold hits
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases e : mark i
  · rw [if_pos e]
    exact hits.eq_one.mpr ⟨s.2,Prod.ext e rfl,fun _ k => (congrArg Prod.snd k).symm⟩
  rw [if_neg e]
  exact hits.eq_zero.mpr (fun _ k => e (congrArg Prod.fst k))

lemma even_sites : Even (Fintype.card (Site Q)) := by
  simp [Site,Fintype.card_prod]

end
end TorsionRealization.Wiring
