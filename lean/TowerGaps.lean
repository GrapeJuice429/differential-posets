import TowerSplit

/-!
# Gap partitions

Reading parts as column lengths, a singleton is a column of height one.
Deleting the rightmost such column removes a box from the first row.
The complementary diagrams count the gap, including rank zero.
-/

noncomputable section
namespace Critical.Young
open YoungDiagram
open scoped Classical

variable {c n : ℕ} {j l : Fin c}

def hasSingle (j : Fin c) (A : DiagramsAt c n) : Prop :=
  (A.val j).rowLen 1 < (A.val j).rowLen 0

abbrev GapShape (j : Fin c) (n : ℕ) := {A : DiagramsAt c n // ¬ hasSingle j A}

theorem single_iff (j : Fin c) (A : DiagramsAt c n) :
    hasSingle j A ↔ ∃ b, (A.val j).colLen b = 1 := by
  unfold hasSingle
  constructor
  · intro h
    let b := (A.val j).rowLen 1
    have h₀ : 0 < (A.val j).colLen b := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
    have h₁ : ¬ 1 < (A.val j).colLen b :=
      fun hb => end_missing _ _ (mem_iff_lt_colLen.mpr hb)
    exact ⟨b,by omega⟩
  · rintro ⟨b,hb⟩
    have h₀ : b < (A.val j).rowLen 0 := mem_iff_lt_rowLen.mp
      (mem_iff_lt_colLen.mpr (show 0 < (A.val j).colLen b by omega))
    have h₁ : ¬ b < (A.val j).rowLen 1 := fun h =>
      (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)).ne hb.symm
    omega

theorem bump_inj (j : Fin c) : Function.Injective (fun A : DiagramsAt c n => bump A j) := by
  intro A B h
  by_contra hn
  have ha := (bump_edge A j).le
  have hb := (bump_edge B j).le
  change bump A j = bump B j at h
  rw [h] at ha
  rw [← h] at hb
  exact (triangular hn ha).not_gt (triangular (Ne.symm hn) hb)

theorem bump_single (j : Fin c) (A : DiagramsAt c n) : hasSingle j (bump A j) := by
  let μ := A.val j
  have hm : (0,μ.rowLen 0) ∈ addBox μ 0 (zero_addable μ) := Finset.mem_insert_self _ _
  have hn : (1,μ.rowLen 0) ∉ addBox μ 0 (zero_addable μ) := by
    intro h
    have h' := (Finset.mem_insert.mp h).resolve_left (by simp)
    exact end_missing _ _ (μ.up_left_mem (Nat.zero_le 1) le_rfl h')
  simp only [hasSingle, bump, insertAt, Function.update_self]
  exact lt_of_le_of_lt (le_of_not_gt fun h => hn (mem_iff_lt_rowLen.mpr h))
    (mem_iff_lt_rowLen.mp hm)

theorem bump_onto (j : Fin c) (B : DiagramsAt c (n+1)) (h : hasSingle j B) :
    ∃ A : DiagramsAt c n, bump A j = B := by
  have hr : 0 ∈ removable (B.val j) := mem_removable.mpr h
  let A := removeAt B j 0 hr
  have he : Edge A.val B.val j := edge_remove _ _ _ _
  obtain ⟨i,ha,hri,hadd,hrem⟩ := corner_of_edge he.2.1 he.2.2
  have hzero : i = 0 := removeBox_inj (hj := hr) (hrem.trans (by
    simp only [A, removeAt, Function.update_self]))
  subst i
  refine ⟨A,Subtype.ext (funext fun l => ?_)⟩
  by_cases hl : l = j
  · subst l; simpa only [bump, insertAt, Function.update_self] using hadd
  · exact ((bump_edge A j).1 _ hl).symm.trans (he.1 _ hl)

theorem gap_count (j : Fin c) (n : ℕ) :
    gap (ranks c) n = Fintype.card (GapShape j n) := by
  rw [Fintype.card_subtype_compl]
  cases n with
  | zero =>
    have h : IsEmpty {A : DiagramsAt c 0 // hasSingle j A} := by
      refine ⟨fun A => ?_⟩
      have hn := A.property
      have hb := width_le A.val j
      exact hn.not_ge (hb.trans (Nat.zero_le _))
    rw [Fintype.card_eq_zero (α := {A : DiagramsAt c 0 // hasSingle j A}), Nat.sub_zero]
    rfl
  | succ n =>
    let f (A : DiagramsAt c n) : {B : DiagramsAt c (n+1) // hasSingle j B} :=
      ⟨bump A j,bump_single j A⟩
    have hf : Function.Bijective f := by
      refine ⟨fun _ _ e => bump_inj j (congrArg Subtype.val e), ?_⟩
      rintro ⟨B,hB⟩
      obtain ⟨A,ha⟩ := bump_onto j B hB
      exact ⟨A,Subtype.ext ha⟩
    rw [← Fintype.card_congr (Equiv.ofBijective f hf)]
    rfl

theorem ranks_mono (hc : 0 < c) : Monotone (ranks c) :=
  monotone_nat_of_le_succ fun _ => Fintype.card_le_of_injective _ (bump_inj ⟨0,hc⟩)

theorem other_color (h : j ≠ l) (A : DiagramsAt c n) :
    hasSingle j (bump A l) ↔ hasSingle j A := by
  unfold hasSingle
  rw [← (bump_edge A l).1 j h]

def bump_other (h : j ≠ l) (A : GapShape j n) : GapShape j (n+1) :=
  ⟨bump A.val l, fun hs => A.property ((other_color h A.val).mp hs)⟩

theorem bump_other_inj (h : j ≠ l) : Function.Injective (bump_other (n := n) h) :=
  fun _ _ e => Subtype.ext (bump_inj l (congrArg Subtype.val e))

theorem gaps_mono (hc : 2 ≤ c) : Monotone (gap (ranks c)) := by
  let a : Fin c := ⟨0,by omega⟩
  let b : Fin c := ⟨1,by omega⟩
  have h : a ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  apply monotone_nat_of_le_succ
  intro n
  rw [gap_count a, gap_count a]
  exact Fintype.card_le_of_injective _ (bump_other_inj h)

def monochrome (t : Fin c) : (n : ℕ) → DiagramsAt c n
  | 0 => Gaetz.emptyTuple c
  | n+1 => bump (monochrome t n) t

theorem mono_no_other (h : j ≠ l) (n : ℕ) : ¬ hasSingle j (monochrome l n) := by
  induction n with
  | zero =>
    intro h
    exact h.not_ge ((width_le _ j).trans (Nat.zero_le _))
  | succ n ih => exact fun hs => ih ((other_color h _).mp hs)

theorem gaps_strict (hc : 3 ≤ c) : StrictMono (gap (ranks c)) := by
  let a : Fin c := ⟨0,by omega⟩
  let b : Fin c := ⟨1,by omega⟩
  let t : Fin c := ⟨2,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hat : a ≠ t := by simp [a,t]
  have hbt : b ≠ t := by simp [b,t]
  apply strictMono_nat_of_lt_succ
  intro n
  rw [gap_count a, gap_count a]
  apply Fintype.card_lt_of_injective_not_surjective _ (bump_other_inj hab)
  intro hs
  obtain ⟨A,he⟩ := hs ⟨monochrome t (n+1),mono_no_other hat _⟩
  have h : bump A.val b = monochrome t (n+1) := congrArg Subtype.val he
  exact mono_no_other hbt _ (h ▸ bump_single b A.val)

end Critical.Young
