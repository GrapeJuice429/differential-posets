import ExampleBinaryTwelve

/-!
# The prescribed quartets in the second marked binary plane at twelve

The paper marks an *edge* at both ends. In the local binary templates,
`marks` instead records slots of reduced replication. For example, a
marked edge has replication nine at its high end and five at its low end.
The two sets used for the high-end replacements must be kept separate
even though both sets have replication seven.
-/

namespace TorsionRealization.TwelveBinary
open Binary Differential Finset Graph Matrix
open scoped Classical
noncomputable section

/-- The twelve marked edges, with either orientation. -/
def held (p q : Point) : Bool :=
  decide ((p.val < 6 ∧ 6 ≤ q.val ∧ q.val < 9 ∧ q.val - 6 ≠ p.val / 2) ∨
    (q.val < 6 ∧ 6 ≤ p.val ∧ p.val < 9 ∧ p.val - 6 ≠ q.val / 2))

def highNeighbors (p : Point) := (slots p).filter fun q => q.val < 6
def unmarkedLow (p : Point) := (slots p).filter fun q => 6 ≤ q.val ∧ ¬held p q
def markedNeighbors (p : Point) := (slots p).filter fun q => held p q

/-- The two specified high quartets, the single selected low quartet,
or no replacements at an unselected low point. -/
def quartets (p : Point) : Finset (Finset (Line Point)) :=
  if p.val < 6 then
    {(highNeighbors p).image (edge p), (unmarkedLow p).image (edge p)}
  else if p.val < 9 then {(markedNeighbors p).image (edge p)}
  else ∅

lemma held_incidence : (∀ p q, held p q → active p q) ∧
    ∀ p, (markedNeighbors p).card = if p.val < 6 then 2 else if p.val < 9 then 4 else 0 := by
  decide

lemma quartet_union (p : Point) : marked (quartets p) = plan.M p := by
  change marked (quartets p) = (marks p).image (edge p)
  rw [quartets]
  split
  · rename_i hp
    have h := (by decide : ∀ i : Point, i.val < 6 →
      marks i = highNeighbors i ∪ unmarkedLow i) p hp
    rw [h,image_union]
    ext i
    simp [mem_marked]
  split
  · rename_i hp hq
    rw [(by decide : ∀ i : Point, ¬i.val < 6 → i.val < 9 → marks i = markedNeighbors i) p hp hq]
    ext i
    simp [mem_marked]
  · rename_i _ hq
    rw [(by decide : ∀ i : Point, ¬i.val < 9 → marks i = ∅) p hq]
    ext i
    simp [mem_marked]

/-- On the high star, positions 0–3 are the four high neighbors,
5–8 are the four unmarked low neighbors, and 4 and 9 receive the
remaining two marked edges, in increasing order of the low endpoint. -/
def highIndex (p q : Point) : Fin 10 :=
  if h : q.val < 6 then
    ⟨q.val - (if q.val / 2 < p.val / 2 then 0 else 2), by omega⟩
  else if 9 ≤ q.val then ⟨q.val - 3,by omega⟩
  else if q.val - 6 = p.val / 2 then 5
  else if q.val = 6 ∨ (q.val = 7 ∧ p.val / 2 = 0) then 4 else 9

lemma high_coordinates : ∀ p : Point, p.val < 6 →
    (slots p).image (highIndex p) = univ ∧
    ((slots p).filter fun q => highIndex p q ∈ ({0,1,2,3} : Finset (Fin 10))) =
      highNeighbors p ∧
    ((slots p).filter fun q => highIndex p q ∈ ({5,6,7,8} : Finset (Fin 10))) =
      unmarkedLow p := by
  decide

section Transport
variable {V A C : Type} [Fintype A]

/-- A specified scheme in local coordinates, including the identity of
the pulled-back quartets, the colors of all outside lines and every block. -/
def Uses (S W : Finset V) (Q : Finset (Finset V)) (R : Finset (Finset A))
    (mates : C → A → A → Prop) (full : C → Prop) (F : Finset (Finset V)) : Prop :=
  ∃ (f : V → A) (g : V → C), Chart S univ f ∧ Set.InjOn g ↑W ∧
    R.image (pull S f) = Q ∧
    F = family S W Q (picks Q (fun u i j => mates (g u) (f i) (f j)) (full ∘ g))

def Coordinates (S : Finset V) (Q : Finset (Finset V)) (R : Finset (Finset A)) : Prop :=
  ∃ f, Chart S univ f ∧ R.image (pull S f) = Q

end Transport

lemma high_coordinates_exact (p : Point) (hp : p.val < 6) :
    Coordinates (plan.S p) (quartets p) highQuartets := by
  obtain ⟨onto,first,second⟩ := high_coordinates p hp
  let f := highIndex p ∘ Function.invFun (edge p)
  have hf (q) : f (edge p q) = highIndex p q :=
    congrArg (highIndex p) (Function.leftInverse_invFun (edge_inj p) q)
  have cover : @image _ _ (Classical.typeDecidableEq _) f (plan.S p) = univ := by
    change @image _ _ (Classical.typeDecidableEq _) f ((slots p).image (edge p)) = univ
    rw [← onto]
    ext i
    simp only [mem_image]
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      exact ⟨q,hq,(hf q).symm⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨_,⟨q,hq,rfl⟩,hf q⟩
  have convert (a : Finset (Fin 10)) :
      pull (plan.S p) f a = ((slots p).filter fun q => highIndex p q ∈ a).image (edge p) := by
    change pull ((slots p).image (edge p)) f a = _
    ext i
    simp only [mem_pull,mem_image]
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hi⟩
      exact ⟨q,mem_filter.mpr ⟨hq,hf q ▸ hi⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q,(mem_filter.mp hq).1,rfl⟩,(hf q).symm ▸ (mem_filter.mp hq).2⟩
  refine ⟨f,⟨?_,cover⟩,?_⟩
  · apply (@card_image_iff _ _ (plan.S p) f (Classical.typeDecidableEq _)).mp
    rw [cover,card_univ,Fintype.card_fin,plan.S_size]
    exact (show (slots p).card = 10 by rw [sizes,if_pos hp]).symm
  · simp only [mem_insert,mem_singleton] at first second
    ext i
    simp [highQuartets,convert,first,second,quartets,hp]

lemma low_coordinates (p : Point) (hp : ¬p.val < 6) (hs : p.val < 9) :
    Coordinates (plan.S p) (quartets p) lowQuartets := by
  have size : (plan.S p).card = 8 := (plan.S_size p).trans ((sizes p).trans (if_neg hp))
  have count : (plan.M p).card = 4 := by
    rw [plan.M_size]
    change (marks p).card = _
    rw [mark_sizes,if_neg hp,if_pos hs]
  obtain ⟨f,c,h⟩ := slot_chart ({0,1,2,3} : Finset (Fin 8)) (plan.M_sub p)
    (size.trans (Fintype.card_fin _).symm) (count.trans (by decide))
  have q : quartets p = {plan.M p} := by
    rw [← quartet_union,quartets,if_neg hp,if_pos hs]
    simp [marked]
  refine ⟨f,c,?_⟩
  ext i
  simp [q,lowQuartets,h]

lemma ordinary_coordinates (p : Point) (hp : ¬p.val < 9) :
    Coordinates (plan.S p) (quartets p) (∅ : Finset (Finset (Round.Point 7))) := by
  have size : (plan.S p).card = Fintype.card (Round.Point 7) := by
    rw [plan.S_size]
    change (slots p).card = _
    simp [sizes,show ¬p.val < 6 by omega,Round.Point]
  obtain ⟨f,c,_⟩ := slot_chart ∅ (empty_subset (plan.S p)) size rfl
  refine ⟨f,c,?_⟩
  simp [quartets,show ¬p.val < 6 by omega,hp]

section Transport
variable {V A C : Type}

def outside (T S : Finset V) := T \ S

/-- Intersecting each block with the active slots recovers exactly the
specified family of four-sets among the traces of cardinality four. -/
def FourSets (S : Finset V) (Q F : Finset (Finset V)) : Prop :=
  ∀ q, q ∈ Q ↔ q.card = 4 ∧ ∃ b ∈ F, b ∩ S = q

lemma four_sets {S W : Finset V} {Q : Finset (Finset V)}
    (h : Packing S Q) (d : Disjoint S W) (pick : V → Finset V → Prop) :
    FourSets S Q (family S W Q pick) := by
  intro q
  constructor
  · intro hq
    exact ⟨h.size q hq,_,aug_mem (replaced hq),h.trim d (replaced hq)⟩
  · rintro ⟨size,b,hb,rfl⟩
    rcases mem_family.mp hb with rfl|⟨a,ha,rfl⟩
    · rw [disjoint_iff_inter_eq_empty.mp d.symm,card_empty] at size
      contradiction
    rw [h.trim d ha] at size ⊢
    exact (mem_base.mp ha).resolve_right (fun e => by rw [e.1.2] at size; contradiction)

/-- Transfer the chosen coordinates, retaining both the scheme and its
visible four-sets in the same family that gives the local saving. -/
lemma transport [Fintype A] [Fintype C] [Nonempty C]
    {T S M : Finset V} {Q : Finset (Finset V)}
    {R : Finset (Finset A)} {mates : C → A → A → Prop} {full : C → Prop}
    {s k : ℕ} (H : Scheme R univ mates full) (coords : Coordinates S Q R)
    (union : marked Q = M) (sub : S ⊆ T) (ht : T.card = 13) (hs : S.card = s)
    (room : 3 ≤ s) (spare : 4 * R.card + 2 ≤ s) (small : s ≤ 12)
    (how : 13 - s ≤ Fintype.card C) (all : R.card = 0 ∨ 13 - s = Fintype.card C)
    (cost : saved 12 s R.card (R.card * (univ.filter full).card) = k) :
    ∃ F, (Local T S M F ∧ saving F = k) ∧ Uses S (outside T S) Q R mates full F ∧
      FourSets S Q F := by
  obtain ⟨f,c,rfl⟩ := coords
  let W := outside T S
  have d : Disjoint S W := disjoint_sdiff_self_right
  have tot : S ∪ W = T := union_sdiff_of_subset sub
  have wc : W.card = 13 - s := by rw [show W = T \ S from rfl,card_sdiff_of_subset sub,ht,hs]
  have nw := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨g,gi,gc⟩ := color_injection (W := W) (colors := (univ : Finset C))
    (by rw [wc,card_univ]; exact how)
  have h := pack_pull c H.packing
  have rc := card_image_of_injective R (pull_injective c)
  have m := (H.transfer c gi gc).choice h
  have count : R.card * (W.filter (full ∘ g)).card = R.card * (univ.filter full).card := by
    rcases all with z|e
    · rw [z,zero_mul,zero_mul]
    have image : W.image g = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_image_of_injOn gi,card_univ,wc,e])
    rw [← image,filter_image,card_image_of_injOn]
    · rfl
    exact gi.mono fun _ hu => (mem_filter.mp hu).1
  refine ⟨_,⟨?_,?_⟩,⟨f,g,c,gi,rfl,rfl⟩,four_sets h d _⟩
  · have loc := m.local_family h d nw (by omega) (by omega)
    rwa [union,tot] at loc
  · have eq := m.saving_eq h d nw
    rw [Matching.selected_eq,rc,tot,ht,hs,wc,count] at eq
    rw [← cost,saved]
    unfold W at eq
    omega

end Transport

/-- Three cross matchings at a high point, four cross matchings and the
quartet class at a selected low point, or five round-robin matchings. -/
def Schedule (p : Point) (F : Finset (Finset (Line Point))) : Prop :=
  let S := plan.S p
  let W := outside (fan p) S
  if p.val < 6 then
    Uses S W (quartets p) highQuartets (fun u i j => highPartner u i = j) (fun _ => False) F
  else if p.val < 9 then
    Uses S W (quartets p) lowQuartets (fun u i j => lowPartner u i = j) (fun u => u = 4) F
  else Uses S W (quartets p) (∅ : Finset (Finset (Round.Point 7))) paired (fun _ => False) F

lemma install (p : Point) :
    ∃ F, (Local (fan p) (plan.S p) (plan.M p) F ∧ saving F = cost p) ∧
      Schedule p F ∧ FourSets (plan.S p) (quartets p) F := by
  have ht : (fan p).card = 13 := by rw [Graph.size,plan.points]
  have hs : (plan.S p).card = if p.val < 6 then 10 else 8 := (plan.S_size p).trans (sizes p)
  simp only [Schedule,cost]
  by_cases hp : p.val < 6
  · simp only [if_pos hp] at hs ⊢
    apply transport high_scheme (high_coordinates_exact p hp) (quartet_union p) (plan.S_sub p) ht hs
    · decide
    · decide
    · decide
    · simp
    · right; simp
    · simp; decide
  simp only [if_neg hp] at hs ⊢
  by_cases hq : p.val < 9
  · simp only [if_pos hq]
    apply transport low_scheme (low_coordinates p hp hq) (quartet_union p) (plan.S_sub p) ht hs
    · decide
    · decide
    · decide
    · simp
    · right; simp
    · have q : (@filter (Fin 5) (fun u => u = 4) (fun _ => Classical.propDecidable _) univ) = {4} := by
        ext i
        simp
      rw [q]
      decide
  simp only [if_neg hq]
  apply transport (plain_scheme (n := 7) (by decide)) (ordinary_coordinates p hq)
    (quartet_union p) (plan.S_sub p) ht hs
  · decide
  · simp
  · decide
  · simp
  · left; rfl
  · simp; decide

/-- Recover the replacements from the actual matrix, without even having
to specify the star to which a row belongs. A row intersecting the active
star in four places cannot come from a singleton or another star. -/
lemma readback {P V U B : Type} [Fintype P] [Fintype V] {r : ℕ} {D : Stars r P V}
    (L : Layout D) {p : P} {S : Finset V} {Q : Finset (Finset V)} (sub : S ⊆ D.star p)
    (four : FourSets S Q (L.family p)) {M : Matrix B U ℤ} (b : V ≃ U) (c : L.Top ≃ B)
    (inc : ∀ i j, M (c i) (b j) = L.C i j) (q : Finset V) :
    q ∈ Q ↔ q.card = 4 ∧ ∃ k, ∀ i, i ∈ q ↔ i ∈ S ∧ M k (b i) = 1 := by
  have row (k : L.Top) (i : V) : i ∈ S ∧ M (c k) (b i) = 1 ↔ i ∈ L.row k ∩ S := by
    simp [inc,Layout.C,incidence,and_comm]
  rw [four q]
  constructor
  · rintro ⟨size,t,ht,rfl⟩
    let k : L.Top := .inl ⟨p,⟨t,ht⟩⟩
    exact ⟨size,c k,fun i => (row k i).symm⟩
  rintro ⟨size,k,eq⟩
  obtain ⟨k,rfl⟩ := c.surjective k
  have h : q = L.row k ∩ S := by ext i; rw [eq,row]
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < q.card by omega)
  obtain ⟨xr,xs⟩ := mem_inter.mp (h ▸ hx : x ∈ L.row k ∩ S)
  obtain ⟨yr,ys⟩ := mem_inter.mp (h ▸ hy : y ∈ L.row k ∩ S)
  rcases k with (⟨t,a⟩|⟨v,n⟩)
  · have pt : p = t := D.common_unique ne (sub xs) (sub ys)
      ((L.partitions t).inside _ a.2 xr) ((L.partitions t).inside _ a.2 yr)
    subst t
    exact ⟨size,a,a.2,h.symm⟩
  exact (ne ((mem_singleton.mp xr).trans (mem_singleton.mp yr).symm)).elim

/-- The local loads at an endpoint of an active edge. -/
def occurrences (p q : Point) :=
  if held p q then (if p.val < 6 then 9 else 5) else 7

lemma local_load : ∀ p q, active p q → load (slots p) (marks p) q = occurrences p q := by
  decide

/-- The actual two up matrices, binary labels, local schedules, counts and marked
pairing all refer to the same ordinary order. -/
theorem second_plane_exact :
    (ranks 0 = 1 ∧ ranks 1 = 12 ∧ ranks 2 = 90 ∧ ranks 3 = 600) ∧
    ∃ (L : Layout (stars plan.positive plan.points))
      (X : Type) (_ : PartialOrder X) (o : Ordinary 12 ranks X)
      (a : Point ≃ Fin (ranks 1)) (b : Line Point ≃ Fin (ranks 2)) (c : L.Top ≃ Fin (ranks 3))
      (e : Cok (upZ o 2)ᵀ ≃+ ZMod 2),
      (∀ i j, upZ o 1 (b i) (a j) = (stars plan.positive plan.points).D i j) ∧
      (∀ i j, upZ o 2 (c i) (b j) = L.C i j) ∧
      (∀ p q, Prefix.labels e (b (edge p q)) = if active p q then 1 else 0) ∧
      (∀ p, Prefix.labels e (b (tip p)) = 0) ∧
      (∀ p, Schedule p (L.family p)) ∧
      (∀ p q, q ∈ quartets p ↔ q.card = 4 ∧ ∃ k, ∀ i,
        i ∈ q ↔ i ∈ plan.S p ∧ upZ o 2 k (b i) = 1) ∧
      (∀ p q, active p q → reps (L.family p) (edge p q) = occurrences p q ∧
        L.extra (edge p q) = 0) ∧
      (∀ p i, i ∈ fan p → i ∉ plan.S p → reps (L.family p) i ≤ 6 ∧ 0 < L.extra i) ∧
      Prefix.binaryWeight e = 54 ∧
      Nonempty (TorCok (upZ o 2) ≃+ ZMod 2) ∧
      Nonempty (Isometry (ordinaryMarked o) (RankOne.plane 2 (by decide) 1)) := by
  choose F val spec using install
  let E : Plan 12 Point := { plan with schedule := some (fun p => ⟨F p,val p⟩) }
  have live (p) : p ∈ E.live := mem_univ _
  have onRanks : OnRanks ranks E.layout := by
    have costEq : ∑ i, E.save i = 636 := by
      change (∑ i : Point, cost i) = _
      decide
    have h := E.ranks
    rwa [costEq] at h
  obtain ⟨X,po,o,a,b,c,h₁,h₂,_⟩ := onRanks.upZ
  obtain ⟨g,hg⟩ := Reindex.generators c b h₂
  obtain ⟨f,hf⟩ := E.identify ⟨0,live _⟩
  let e := g.trans f
  have labels (i) : Prefix.labels e (b i) = E.indicator i := by
    rw [Prefix.labels,show e = g.trans f from rfl,AddEquiv.trans_apply,hg,hf]
  have weight : Prefix.binaryWeight e = 54 := by
    have eq : Small.active (Prefix.labels e) = (Small.active E.indicator).image b := by
      ext i
      obtain ⟨j,rfl⟩ := b.surjective i
      simp [labels]
    rw [Prefix.binaryWeight,eq,card_image_of_injective _ b.injective]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [E.weight]
    change (∑ i : Point, (slots i).card) = _
    simp_rw [sizes]
    decide
  refine ⟨ranks_eq,E.layout,X,po,o,a,b,c,e,h₁,h₂,?_,?_,fun p => (spec p).1,?_,?_,?_,weight,
    ⟨(torCokTranspose _ (ordinary_prefix o).injective).trans e⟩,
    (ordinary_prefix o).binary_marked_plane e 1 (by rw [weight]; decide)⟩
  · intro p q
    rw [labels,E.tag_edge]
    simp [live,show E.slots p = slots p from rfl]
  · intro p
    rw [labels,E.tag_tip]
  · intro p
    exact readback E.layout (p := p) (plan.S_sub p) (spec p).2 b c h₂
  · intro p q h
    have hq : q ∈ E.slots p := mem_slots.mpr h
    exact ⟨(E.exact_load hq).trans (local_load _ _ h),E.complete (live _) hq⟩
  · intro p i hi out
    refine ⟨(E.low_load hi out).trans ?_,E.deficit hi out⟩
    change 1 + (slots p).card / 2 ≤ _
    rw [sizes]
    split <;> decide

end
end TorsionRealization.TwelveBinary
