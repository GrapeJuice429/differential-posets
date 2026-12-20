import ExampleEight
import ExampleBinaryTwelve
import ExampleTernary
import SmallTwelve

/-!
# Exact classification through twelve

The necessity assertions apply to arbitrary ordinary posets. In the
opposite direction the witnesses are the constructed infinite orders.
The marked statement distinguishes the two binary planes at twelve and
the sign of the cyclic pairing at eight.
-/
namespace TorsionRealization
open Differential Matrix
noncomputable section

variable {G G' T : Type*} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup T]

def Isometry.ofSubsingleton [Subsingleton G] [Subsingleton G'] (X : Marked G) (Y : Marked G') :
    Isometry X Y := by
  letI : Unique G := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  letI : Unique G' := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  refine ⟨AddEquiv.ofUnique,?_,?_⟩
  · intro x y
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
    rfl
  · intro x
    rw [Subsingleton.elim x 0,map_zero]
    exact iff_of_true Y.H.zero_mem X.H.zero_mem

theorem small_marked_iff {r : ℕ} (hr : 0 < r) (bound : r ≤ 12) (Y : Marked G) :
    (∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (Isometry (ordinaryMarked o) Y)) ↔
    Subsingleton G ∨
    ((r = 8 ∨ r = 10 ∨ r = 12) ∧ Nonempty (Isometry (RankOne.plane 2 (by decide) 0) Y)) ∨
    (r = 8 ∧ Nonempty (Isometry (squareCyclic 2 (by decide)) Y)) ∨
    (r = 12 ∧ Nonempty (Isometry (RankOne.plane 2 (by decide) 1) Y)) ∨
    (r = 12 ∧ Nonempty (Isometry (RankOne.plane 3 (by decide) 0) Y)) := by
  constructor
  · rintro ⟨p,X,po,o,⟨f⟩⟩
    have zero (h : Subsingleton (TorCok (upZ o 2 * (upZ o 2)ᵀ))) : Subsingleton G :=
      ⟨fun x y => f.toAddEquiv.symm.injective (h.elim _ _)⟩
    rcases bound.eq_or_lt with rfl|lt
    · rcases ordinary_classification_twelve o with ⟨_,z⟩ | ⟨_,b⟩ | ⟨_,⟨g⟩⟩
      · exact .inl (zero z)
      · rcases b with ⟨⟨g⟩⟩|⟨⟨g⟩⟩
        · exact .inr (.inl ⟨.inr (.inr rfl),⟨g.symm.trans f⟩⟩)
        · exact .inr (.inr (.inr (.inl ⟨rfl,⟨g.symm.trans f⟩⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl,⟨g.symm.trans f⟩⟩)))
    · rcases ordinary_classification_below_twelve o lt with ⟨_,z⟩|⟨e,_,⟨⟨g⟩⟩|⟨h,⟨g⟩⟩⟩
      · exact .inl (zero z)
      · exact .inr (.inl ⟨e.imp_right Or.inl,⟨g.symm.trans f⟩⟩)
      · exact .inr (.inr (.inl ⟨h,⟨g.symm.trans f⟩⟩))
  · rintro (z|⟨e,⟨f⟩⟩|⟨rfl,⟨f⟩⟩|⟨rfl,⟨f⟩⟩|⟨rfl,⟨f⟩⟩)
    · obtain ⟨X,po,o,_,hz⟩ := Binary.zero_at hr
      exact ⟨_,X,po,o,⟨Isometry.ofSubsingleton _ _⟩⟩
    · rcases e with rfl|rfl|rfl
      · obtain ⟨X,po,o,_,⟨g⟩,_⟩ := Eight.split_case
        exact ⟨_,X,po,o,⟨g.trans f⟩⟩
      · obtain ⟨X,po,o,_,⟨g⟩⟩ := Binary.Ten.hyperbolic
        exact ⟨_,X,po,o,⟨g.trans f⟩⟩
      · obtain ⟨X,po,o,_,⟨g⟩⟩ := TwelveBinary.first_plane
        exact ⟨_,X,po,o,⟨g.trans f⟩⟩
    · obtain ⟨X,po,o,_,⟨g⟩,_⟩ := Eight.cyclic_case
      exact ⟨_,X,po,o,⟨g.trans f⟩⟩
    · obtain ⟨X,po,o,_,⟨g⟩⟩ := TwelveBinary.second_plane
      exact ⟨_,X,po,o,⟨g.trans f⟩⟩
    · obtain ⟨p,X,po,o,_,_,_,_,_,_,⟨g⟩⟩ := TwelveTernary.realize
      exact ⟨p,X,po,o,⟨g.trans f⟩⟩

private def uniq (A : Type*) [AddCommGroup A] [Subsingleton A] : Unique A :=
  ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩

theorem small_groups_iff {r : ℕ} (hr : 0 < r) (bound : r ≤ 12) :
    (∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      Nonempty (TorCok (upZ o 2) ≃+ T) ∧ Nonempty (TorCok (upZ o 2 * (upZ o 2)ᵀ) ≃+ G)) ↔
    (Subsingleton T ∧ Subsingleton G) ∨
    ((r = 8 ∨ r = 10 ∨ r = 12) ∧ Nonempty (T ≃+ ZMod 2) ∧ Nonempty (G ≃+ ZMod 2 × ZMod 2)) ∨
    (r = 8 ∧ Nonempty (T ≃+ ZMod 2) ∧ Nonempty (G ≃+ ZMod 4)) ∨
    (r = 12 ∧ Nonempty (T ≃+ ZMod 3) ∧ Nonempty (G ≃+ ZMod 3 × ZMod 3)) := by
  constructor
  · rintro ⟨p,X,po,o,⟨e⟩,⟨f⟩⟩
    have zero (ht : Subsingleton (TorCok (upZ o 2)))
        (hg : Subsingleton (TorCok (upZ o 2 * (upZ o 2)ᵀ))) :
        Subsingleton T ∧ Subsingleton G :=
      ⟨⟨fun _ _ => e.symm.injective (ht.elim _ _)⟩,⟨fun _ _ => f.symm.injective (hg.elim _ _)⟩⟩
    rcases bound.eq_or_lt with rfl|lt
    · rcases ordinary_classification_twelve o with ⟨ht,hg⟩|⟨⟨u⟩,b⟩|⟨⟨u⟩,⟨v⟩⟩
      · exact .inl (zero ht hg)
      · rcases b with ⟨⟨v⟩⟩|⟨⟨v⟩⟩ <;>
          exact .inr (.inl ⟨.inr (.inr rfl),⟨e.symm.trans u⟩,⟨f.symm.trans v.toAddEquiv⟩⟩)
      · exact .inr (.inr (.inr ⟨rfl,⟨e.symm.trans u⟩,⟨f.symm.trans v.toAddEquiv⟩⟩))
    · rcases ordinary_classification_below_twelve o lt with ⟨ht,hg⟩|⟨eq,⟨u⟩,⟨⟨v⟩⟩|⟨k,⟨v⟩⟩⟩
      · exact .inl (zero ht hg)
      · exact .inr (.inl ⟨eq.imp_right Or.inl,⟨e.symm.trans u⟩,⟨f.symm.trans v.toAddEquiv⟩⟩)
      · exact .inr (.inr (.inl ⟨k,⟨e.symm.trans u⟩,⟨f.symm.trans v.toAddEquiv⟩⟩))
  · rintro (⟨ht,hg⟩|⟨k,⟨e⟩,⟨f⟩⟩|⟨rfl,⟨e⟩,⟨f⟩⟩|⟨rfl,⟨e⟩,⟨f⟩⟩)
    · obtain ⟨X,po,o,hu,hv⟩ := Binary.zero_at hr
      letI := uniq T
      letI := uniq G
      letI := uniq (TorCok (upZ o 2))
      letI := uniq (TorCok (upZ o 2 * (upZ o 2)ᵀ))
      exact ⟨_,X,po,o,⟨AddEquiv.ofUnique⟩,⟨AddEquiv.ofUnique⟩⟩
    · have h : 8 ≤ r ∧ Even r := by rw [Nat.even_iff]; omega
      obtain ⟨p,X,po,o,⟨u⟩,⟨v⟩⟩ := (binary_split_iff r).mpr h
      exact ⟨p,X,po,o,⟨u.trans e.symm⟩,⟨v.trans f.symm⟩⟩
    · obtain ⟨X,po,o,⟨u⟩,⟨v⟩,_⟩ := Eight.cyclic_case
      exact ⟨_,X,po,o,⟨u.trans e.symm⟩,⟨v.toAddEquiv.trans f.symm⟩⟩
    · obtain ⟨p,X,po,o,_,_,_,_,_,⟨u⟩,⟨v⟩⟩ := TwelveTernary.realize
      exact ⟨p,X,po,o,⟨u.trans e.symm⟩,⟨v.toAddEquiv.trans f.symm⟩⟩

theorem least_torsion_parameter :
    IsLeast {r | ∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X),
      ¬Subsingleton (TorCok (upZ o 2))} 8 := by
  constructor
  · obtain ⟨p,X,po,o,x,hx,_⟩ := (binary_torsion_iff 8).mpr (by decide)
    exact ⟨p,X,po,o,fun h => hx (h.elim _ _)⟩
  · rintro r ⟨_,_,_,o,hn⟩
    exact ordinary_minimal o hn

theorem least_odd_torsion_parameter :
    IsLeast {r | ∃ (p : ℕ → ℕ) (X : Type) (_ : PartialOrder X) (o : Ordinary r p X)
      (m : ℕ) (x : TorCok (upZ o 2)), Odd m ∧ x ≠ 0 ∧ m • x = 0} 12 := by
  constructor
  · obtain ⟨p,X,po,o,_,_,_,_,_,⟨e⟩,_⟩ := TwelveTernary.realize
    refine ⟨p,X,po,o,3,e.symm 1,by decide,?_,?_⟩
    · exact fun h => (by simpa using congrArg e h : False)
    · rw [← map_nsmul,show (3 : ℕ) • (1 : ZMod 3) = 0 by decide,map_zero]
  · rintro r ⟨_,_,_,o,_,_,hm,hx,ht⟩
    exact ordinary_odd_minimal o hm hx ht

theorem twelve_planes_distinct :
    ¬ Nonempty (Isometry (RankOne.plane 2 (by decide) 0) (RankOne.plane 2 (by decide) 1)) := by
  rw [RankOne.residue_classification (RankOne.plane_residue 0) (RankOne.plane_residue 1)]
  decide

end
end TorsionRealization
