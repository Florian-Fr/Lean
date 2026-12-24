module

public import TopComb.TransformationGroups.FamilyJoin.Absorption
public import TopComb.TransformationGroups.ClosedCone

/-!
# The join of two compact spaces inside the product of the cones

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.6, (6.18), Exercise 2, p. 50.
Let `CX = X × [0, 1] / X × 0` be the cone on `X` (`TopComb.ClosedCone X`). For compact spaces `X`
and `Y`, both not empty, the join `X * Y` with the Milnor topology is the subspace of `CX × CY`
consisting of the points `(s x, t y)` with `s + t = 1`.

* `MilnorJoinPair.toCones`: the map `X * Y → CX × CY`, `(s x, t y) ↦ (s x, t y)`;
* `MilnorJoinPair.range_toCones`: its image is the set of the points `(a, b)` whose cone
  coordinates have the sum `1`;
* `MilnorJoinPair.isEmbedding_toCones`: it is an embedding if `X` and `Y` are compact.

No separation axiom is needed. For empty `X` and nonempty `Y` the quotient `CX` is empty but the
join `X * Y = Y` is not, so that this case has to be excluded.
-/

@[expose] public section

noncomputable section

open Set Topology Function

namespace TopComb

namespace MilnorJoinPair

variable {X Y : Type*}

/-- The weight of `X` in a point of `X * Y`, as a point of the unit interval. -/
def fstWeight (p : MilnorJoinPair X Y) : unitInterval :=
  ⟨1 - p.weight true, sub_nonneg.mpr (p.weight_le_one _), sub_le_self _ (p.nonneg _)⟩

/-- The weight of `Y` in a point of `X * Y`, as a point of the unit interval. -/
def sndWeight (p : MilnorJoinPair X Y) : unitInterval :=
  ⟨p.weight true, p.nonneg _, p.weight_le_one _⟩

theorem fstWeight_ne_zero_iff {p : MilnorJoinPair X Y} :
    p.fstWeight ≠ 0 ↔ 0 < 1 - p.weight true := by
  rw [← unitInterval.pos_iff_ne_zero]
  exact Iff.rfl

theorem sndWeight_ne_zero_iff {p : MilnorJoinPair X Y} : p.sndWeight ≠ 0 ↔ 0 < p.weight true := by
  rw [← unitInterval.pos_iff_ne_zero]
  exact Iff.rfl

open scoped Classical in
/-- The coordinate in `X`, with an arbitrary value where it is not defined. -/
def fstTotal [Nonempty X] (p : MilnorJoinPair X Y) : X :=
  if h : 0 < 1 - p.weight true then p.fst h else Classical.arbitrary X

open scoped Classical in
/-- The coordinate in `Y`, with an arbitrary value where it is not defined. -/
def sndTotal [Nonempty Y] (p : MilnorJoinPair X Y) : Y :=
  if h : 0 < p.weight true then p.snd h else Classical.arbitrary Y

theorem fstTotal_eq [Nonempty X] (p : MilnorJoinPair X Y) (h : 0 < 1 - p.weight true) :
    p.fstTotal = p.fst h := dite_eq_left h

theorem sndTotal_eq [Nonempty Y] (p : MilnorJoinPair X Y) (h : 0 < p.weight true) :
    p.sndTotal = p.snd h := dite_eq_left h

/-- The map `X * Y → CX × CY` which sends `(s x, t y)`, `s + t = 1`, to the pair of the points
`s x` and `t y` of the cones (tom Dieck, *Transformation Groups*, (6.18), Exercise 2). -/
def toCones [Nonempty X] [Nonempty Y] (p : MilnorJoinPair X Y) : ClosedCone X × ClosedCone Y :=
  (ClosedCone.mk p.fstWeight p.fstTotal, ClosedCone.mk p.sndWeight p.sndTotal)

/-- The value of `toCones` at the point `((1 - t) x, t y)` of the join. -/
theorem toCones_pair [Nonempty X] [Nonempty Y] (t : unitInterval) (x : X) (y : Y) :
    toCones (pair t t.2.1 t.2.2 (fun _ => x) fun _ => y) =
      (ClosedCone.mk (unitInterval.symm t) x, ClosedCone.mk t y) := by
  refine Prod.ext (ClosedCone.mk_eq_mk_iff.mpr ⟨rfl, ?_⟩) (ClosedCone.mk_eq_mk_iff.mpr ⟨rfl, ?_⟩)
  · by_cases h : 0 < 1 - (t : ℝ)
    · exact .inr (dite_eq_left h)
    · exact .inl (not_not.mp fun h' => h (fstWeight_ne_zero_iff.mp h'))
  · by_cases h : 0 < (t : ℝ)
    · exact .inr (dite_eq_left h)
    · exact .inl (not_not.mp fun h' => h (sndWeight_ne_zero_iff.mp h'))

theorem injective_toCones [Nonempty X] [Nonempty Y] :
    Injective (toCones : MilnorJoinPair X Y → _) := by
  intro p q h
  obtain ⟨-, h1⟩ := ClosedCone.mk_eq_mk_iff.mp (congrArg Prod.fst h)
  obtain ⟨hw, h2⟩ := ClosedCone.mk_eq_mk_iff.mp (congrArg Prod.snd h)
  refine ext' (congrArg Subtype.val hw) (fun hp hq => ?_) fun hp hq => ?_
  · rw [← fstTotal_eq p hp, ← fstTotal_eq q hq]
    exact h1.resolve_left (fstWeight_ne_zero_iff.mpr hp)
  · rw [← sndTotal_eq p hp, ← sndTotal_eq q hq]
    exact h2.resolve_left (sndWeight_ne_zero_iff.mpr hp)

/-- The image of `X * Y` in `CX × CY` consists of the points whose cone coordinates have the
sum `1`. -/
theorem range_toCones [Nonempty X] [Nonempty Y] : range (toCones : MilnorJoinPair X Y → _) =
    {c | (ClosedCone.coord c.1 : ℝ) + ClosedCone.coord c.2 = 1} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact sub_add_cancel _ _
  · intro h
    induction a using ClosedCone.ind with
    | h s x =>
      induction b using ClosedCone.ind with
      | h t y =>
        have hs : s = unitInterval.symm t := Subtype.ext (eq_sub_of_add_eq h)
        exact ⟨_, (toCones_pair t x y).trans (by rw [hs])⟩

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_fstWeight : Continuous (fstWeight : MilnorJoinPair X Y → unitInterval) :=
  (continuous_const.sub (IndexedMilnorJoin.continuous_weight true)).subtype_mk _

theorem continuous_sndWeight : Continuous (sndWeight : MilnorJoinPair X Y → unitInterval) :=
  (IndexedMilnorJoin.continuous_weight true).subtype_mk _

theorem continuousOn_fstTotal [Nonempty X] :
    ContinuousOn (fstTotal : MilnorJoinPair X Y → X) {p | p.fstWeight ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let r : {p : MilnorJoinPair X Y | p.fstWeight ≠ 0} →
      {p : MilnorJoinPair X Y // 0 < 1 - p.weight true} :=
    fun p => ⟨p.1, fstWeight_ne_zero_iff.mp p.2⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  exact (continuous_fst.comp hr).congr fun p => (fstTotal_eq p.1 (r p).2).symm

theorem continuousOn_sndTotal [Nonempty Y] :
    ContinuousOn (sndTotal : MilnorJoinPair X Y → Y) {p | p.sndWeight ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let r : {p : MilnorJoinPair X Y | p.sndWeight ≠ 0} →
      {p : MilnorJoinPair X Y // 0 < p.weight true} :=
    fun p => ⟨p.1, sndWeight_ne_zero_iff.mp p.2⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  exact (continuous_snd.comp hr).congr fun p => (sndTotal_eq p.1 (r p).2).symm

theorem continuous_toCones [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y] :
    Continuous (toCones : MilnorJoinPair X Y → _) :=
  (ClosedCone.continuous_mk_comp continuous_fstWeight continuousOn_fstTotal).prodMk
    (ClosedCone.continuous_mk_comp continuous_sndWeight continuousOn_sndTotal)

/-- The point `(s x, t y)` of the join given by two points `s x`, `t y` of the cones with
`s + t = 1`. -/
def ofCones [Nonempty X] [Nonempty Y]
    (c : {c : ClosedCone X × ClosedCone Y |
      (ClosedCone.coord c.1 : ℝ) + ClosedCone.coord c.2 = 1}) : MilnorJoinPair X Y :=
  pair (ClosedCone.coord c.1.2) (ClosedCone.coord c.1.2).2.1 (ClosedCone.coord c.1.2).2.2
    (fun _ => ClosedCone.base c.1.1) fun _ => ClosedCone.base c.1.2

theorem continuous_ofCones [Nonempty X] [Nonempty Y] :
    Continuous (ofCones : _ → MilnorJoinPair X Y) := by
  have h2 : Continuous fun c : {c : ClosedCone X × ClosedCone Y |
      (ClosedCone.coord c.1 : ℝ) + ClosedCone.coord c.2 = 1} => ClosedCone.coord c.1.2 :=
    ClosedCone.continuous_coord.comp (_root_.continuous_snd.comp continuous_subtype_val)
  refine continuous_pair (continuous_subtype_val.comp h2) ?_ ?_
  · refine ClosedCone.continuousOn_base.comp_continuous
      ((_root_.continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val) ?_
    intro z h
    have h1 : (ClosedCone.coord z.1.1.1 : ℝ) + ClosedCone.coord z.1.1.2 = 1 := z.1.2
    have h2 : (ClosedCone.coord z.1.1.1 : ℝ) = 0 := congrArg Subtype.val h
    have h3 : 0 < 1 - (ClosedCone.coord z.1.1.2 : ℝ) := z.2
    linarith
  · refine ClosedCone.continuousOn_base.comp_continuous
      ((_root_.continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val) ?_
    intro z h
    have h3 := z.2
    change ClosedCone.coord z.1.1.2 = 0 at h
    rw [h] at h3
    exact lt_irrefl _ h3

/-- **The join as a subspace of the product of the cones** (tom Dieck, *Transformation Groups*,
(6.18), Exercise 2): for compact spaces `X` and `Y`, both not empty, the map `X * Y → CX × CY` is
an embedding. -/
theorem isEmbedding_toCones [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y] :
    IsEmbedding (toCones : MilnorJoinPair X Y → _) := by
  have hmem (p : MilnorJoinPair X Y) : toCones p ∈ {c : ClosedCone X × ClosedCone Y |
      (ClosedCone.coord c.1 : ℝ) + ClosedCone.coord c.2 = 1} :=
    range_toCones.subset (mem_range_self p)
  have hinv : LeftInverse ofCones (fun p : MilnorJoinPair X Y => ⟨toCones p, hmem p⟩) := by
    refine fun p => ext' rfl (fun h h' => ?_) fun h h' => ?_
    · refine (ClosedCone.base_mk_of_ne_zero (fstWeight_ne_zero_iff.mpr h') _).trans ?_
      exact fstTotal_eq p h'
    · refine (ClosedCone.base_mk_of_ne_zero (sndWeight_ne_zero_iff.mpr h') _).trans ?_
      exact sndTotal_eq p h'
  exact IsEmbedding.subtypeVal.comp
    (.of_leftInverse hinv continuous_ofCones (continuous_toCones.subtype_mk hmem))

end Topology

section Action

variable {G : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The map `X * Y → CX × CY` is equivariant for the actions of a group on `X` and `Y`. -/
theorem toCones_smul [Nonempty X] [Nonempty Y] (g : G) (p : MilnorJoinPair X Y) :
    toCones (g • p) = g • toCones p := by
  refine Prod.ext (ClosedCone.mk_eq_mk_iff.mpr ⟨rfl, ?_⟩) (ClosedCone.mk_eq_mk_iff.mpr ⟨rfl, ?_⟩)
  · by_cases h : 0 < 1 - p.weight true
    · refine .inr ((fstTotal_eq (g • p) h).trans ?_)
      rw [fstTotal_eq p h]
      rfl
    · exact .inl (not_not.mp fun h' => h (fstWeight_ne_zero_iff.mp h'))
  · by_cases h : 0 < p.weight true
    · refine .inr ((sndTotal_eq (g • p) h).trans ?_)
      rw [sndTotal_eq p h]
      rfl
    · exact .inl (not_not.mp fun h' => h (sndWeight_ne_zero_iff.mp h'))

end Action

end MilnorJoinPair

end TopComb
