module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TomDieck.ChapterI.Section6Classifying
public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.FamilyExercises.JoinAssociative
public import TopComb.TransformationGroups.FamilyExercises.JoinCone
public import TopComb.TransformationGroups.FamilyExercises.RestrictedFamily
public import TopComb.TransformationGroups.FamilyExercises.ComplexModels

/-!
# Chapter I, Section 6: Exercises 1, 2, 4, 6 and 7

T. tom Dieck, *Transformation Groups*, I.(6.18), p. 50. Exercises 3 and 5 are in
`TomDieck.ChapterI.Section6Join` and `TomDieck.ChapterI.Section6Classifying`.

* Exercise 1 asks whether the join with the Milnor topology is associative. It is, for three spaces
  (`exercise_I_6_18_1`) and for families of any size (`exercise_I_6_18_1_family`), and the
  homeomorphisms are equivariant.
* Exercise 2: `CX = X × [0, 1] / X × 0` is `TopComb.ClosedCone X`. The spaces `X` and `Y` are
  assumed to be nonempty, since the quotient `CX` of the empty space is empty while `∅ * Y = Y`.
* Exercise 4 is stated for paracompact Hausdorff smooth `G`-manifolds and a compact Lie group `G`.
* Exercise 6: `𝔉 ∩ L` is `TopComb.subgroupTraceFamily 𝔉 L`, as a set of subgroups of the group `L`.
  For the first statement we read "open" in place of "closed", that is, we use the families which
  contain with a subgroup also its closed subgroups; `exercise_I_6_18_6_closed` shows why. The two
  other statements hold for all families `𝔉` and closed subgroups `L` of a compact Lie group.
* Exercise 7 is proved for closed families (`exercise_I_6_18_7`), as printed, and also for the
  families of Theorem (6.6), which contain the intersections of two of their members
  (`exercise_I_6_18_7_inter`). In both cases the converse holds as well. The group is a compact Lie
  group. `G`-complexes are `TopComb.GCWComplex G`, Chapter II, (1.2).
-/

@[expose] public section

open Set Topology Function MulAction TopComb Manifold

open scoped ContDiff

namespace TomDieck

universe u v

section Join

variable (G : Type*) [Group G]

/-- **Exercise I.(6.18), 1** (p. 50). The join with the Milnor topology is associative: for spaces
`X`, `Y`, `Z` there is a homeomorphism `(X * Y) * Z ≅ X * (Y * Z)` which sends the point
`((1 - s)((1 - t) x, t y), s z)` to `((1 - u) x, u ((1 - v) y, v z))` whenever
`1 - u = (1 - s)(1 - t)` and `u v = s`. It is equivariant if `G` acts on the three spaces. -/
theorem exercise_I_6_18_1 (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z] :
    ∃ e : EquivariantHomeomorph G (MilnorJoinPair (MilnorJoinPair X Y) Z)
        (MilnorJoinPair X (MilnorJoinPair Y Z)),
      ∀ (s t u v : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u)
        (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1), 1 - u = (1 - s) * (1 - t) → u * v = s →
          ∀ (x : X) (y : Y) (z : Z),
            e (.pair s hs0 hs1 (fun _ => .pair t ht0 ht1 (fun _ => x) fun _ => y) fun _ => z) =
              .pair u hu0 hu1 (fun _ => x) fun _ => .pair v hv0 hv1 (fun _ => y) fun _ => z :=
  ⟨MilnorJoinPair.assocEquiv X Y Z G, fun _ _ _ _ hs0 hs1 ht0 ht1 hu0 hu1 hv0 hv1 hu hv x y z =>
    MilnorJoinPair.assocEquiv_pair G hs0 hs1 ht0 ht1 hu0 hu1 hv0 hv1 hu hv x y z⟩

/-- **Exercise I.(6.18), 1** (p. 50), for families of any size. For spaces `X_{ij}` there is a
homeomorphism from the iterated join `*_i (*_j X_{ij})` to `*_{(i, j)} X_{ij}` which multiplies the
weights and keeps the coordinates in the spaces `X_{ij}`. It is equivariant if `G` acts on the
spaces `X_{ij}`. -/
theorem exercise_I_6_18_1_family {A : Type*} {J : A → Type*} (X : ∀ i, J i → Type*)
    [∀ i j, TopologicalSpace (X i j)] [∀ i j, MulAction G (X i j)] :
    ∃ e : EquivariantHomeomorph G (IndexedMilnorJoin fun i => IndexedMilnorJoin (X i))
        (IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2),
      ∀ (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)) (i : A),
        (x.weight i = 0 → ∀ j, (e x).weight ⟨i, j⟩ = 0) ∧
        ∀ h : 0 < x.weight i, ∀ j,
          (e x).weight ⟨i, j⟩ = x.weight i * (x.label i h).weight j ∧
          ∀ (h' : 0 < (e x).weight ⟨i, j⟩) (hj : 0 < (x.label i h).weight j),
            (e x).label ⟨i, j⟩ h' = (x.label i h).label j hj :=
  ⟨IndexedMilnorJoin.sigmaEquiv X G, fun _ _ =>
    ⟨fun h j => IndexedMilnorJoin.sigmaWeight_of_not_pos h.not_gt j,
      fun h j => ⟨IndexedMilnorJoin.sigmaWeight_of_pos h j, fun _ _ => rfl⟩⟩⟩

/-- **Exercise I.(6.18), 2** (p. 50). Let `X` and `Y` be compact spaces, not empty. The join `X * Y`
is the subspace of `CX × CY` of the points `(s x, t y)` with `s + t = 1`: the map
`X * Y → CX × CY`, `((1 - t) x, t y) ↦ ((1 - t) x, t y)`, is an embedding with this image. It is
equivariant if `G` acts on `X` and `Y`. -/
theorem exercise_I_6_18_2 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [Nonempty X] [Nonempty Y] [MulAction G X] [MulAction G Y] :
    ∃ c : MilnorJoinPair X Y → ClosedCone X × ClosedCone Y, IsEmbedding c ∧
      (∀ (t : unitInterval) (x : X) (y : Y),
        c (.pair t t.2.1 t.2.2 (fun _ => x) fun _ => y) =
          (ClosedCone.mk (unitInterval.symm t) x, ClosedCone.mk t y)) ∧
      range c = {p | (ClosedCone.coord p.1 : ℝ) + ClosedCone.coord p.2 = 1} ∧
      ∀ (g : G) (z : MilnorJoinPair X Y), c (g • z) = g • c z :=
  ⟨MilnorJoinPair.toCones, MilnorJoinPair.isEmbedding_toCones, MilnorJoinPair.toCones_pair,
    MilnorJoinPair.range_toCones, MilnorJoinPair.toCones_smul⟩

end Join

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [ParacompactSpace M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I IM

/-- **Exercise I.(6.18), 4** (p. 50). Let `G` be a compact Lie group and `𝔉` a family. A smooth
`G`-manifold `M` with `Iso(M) ⊆ 𝔉` is `𝔉`-numerable. -/
theorem exercise_I_6_18_4 [IsManifold IM ∞ M] {𝔉 : Set (Subgroup G)}
    (hM : ∀ x : M, stabilizer G x ∈ 𝔉) :
    IsFamilyNumerable 𝔉 M := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  exact isFamilyNumerable_of_paracompactSpace hG hM

end Manifolds

section Restriction

variable {G : Type v} [Group G] [TopologicalSpace G] {𝔉 : Set (Subgroup G)} {L : Subgroup G}

/-- **Exercise I.(6.18), 6** (p. 50), the first statement. Let `𝔉` be a family for `G` and `L` a
subgroup of `G`. Then `𝔉 ∩ L = {L ∩ H | H ∈ 𝔉}` is a family for `L`. If `𝔉` is an open family and
`L` is closed, then `𝔉 ∩ L` is an open family; if `𝔉` contains the intersections of two of its
members, so does `𝔉 ∩ L`. -/
theorem exercise_I_6_18_6 (h𝔉 : IsIsotropyFamily 𝔉) :
    IsIsotropyFamily (subgroupTraceFamily 𝔉 L) ∧
      (IsClosed (L : Set G) → IsOpenFamily 𝔉 → IsOpenFamily (subgroupTraceFamily 𝔉 L)) ∧
      ((∀ H ∈ 𝔉, ∀ K ∈ 𝔉, H ⊓ K ∈ 𝔉) →
        ∀ H ∈ subgroupTraceFamily 𝔉 L, ∀ K ∈ subgroupTraceFamily 𝔉 L,
          H ⊓ K ∈ subgroupTraceFamily 𝔉 L) :=
  ⟨⟨isClosed_of_mem_subgroupTraceFamily h𝔉.1, subgroupTraceFamily_conj h𝔉.2⟩,
    fun hL => subgroupTraceFamily_of_le hL, subgroupTraceFamily_inf⟩

/-- The first statement of **Exercise I.(6.18), 6** (p. 50) and closed families. There are a finite
discrete group `G`, a closed family `𝔉` for `G` and a subgroup `L` for which the family `𝔉 ∩ L` is
not closed: `G` is the symmetric group `S₄`, `𝔉` consists of the subgroups of order divisible by
`3`, and `L` is the normal subgroup of order `4`. -/
theorem exercise_I_6_18_6_closed :
    letI : TopologicalSpace (Equiv.Perm (Fin 4)) := ⊥
    ∃ (𝔉 : Set (Subgroup (Equiv.Perm (Fin 4)))) (L : Subgroup (Equiv.Perm (Fin 4))),
      IsIsotropyFamily 𝔉 ∧ IsClosedFamily 𝔉 ∧ ¬ IsClosedFamily (subgroupTraceFamily 𝔉 L) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 4)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 4)) := ⟨rfl⟩
  refine ⟨{H | 3 ∣ Nat.card H}, SymmetricFour.klein,
    ⟨fun _ _ => isClosed_discrete _, fun H hH K g hK => ?_⟩,
    fun H hH K hHK _ => hH.trans (Subgroup.card_dvd_of_le hHK), fun h => ?_⟩
  · have hKH : K = H.comap (MulAut.conj g).toMonoidHom := Subgroup.ext hK
    have e : Nat.card K = Nat.card H := by
      rw [hKH]
      exact Nat.card_congr ((MulAut.conj g).toEquiv.subtypeEquiv fun _ => Iff.rfl)
    exact Dvd.dvd.trans hH (dvd_of_eq e.symm)
  · obtain ⟨H, hH, K, hHK, hK⟩ := SymmetricFour.exists_mem_subgroupTraceFamily_le_notMem
    exact hK (h H hH K hHK (isClosed_discrete _))

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- **Exercise I.(6.18), 6** (p. 50), the second statement. Let `G` be a compact Lie group, `L` a
closed subgroup and `𝔉` a family for `G`. If `X` is an `𝔉`-numerable `G`-space, then `X` is an
`(𝔉 ∩ L)`-numerable `L`-space. -/
theorem exercise_I_6_18_6_numerable (h𝔉 : IsIsotropyFamily 𝔉) (hL : IsClosed (L : Set G))
    {X : Type u} [TopologicalSpace X] [MulAction G X] (hX : IsFamilyNumerable 𝔉 X) :
    IsFamilyNumerable (G := L) (subgroupTraceFamily 𝔉 L) X :=
  have := hG.isTopologicalGroup
  hX.restrictTrace hG h𝔉.1 h𝔉.2 hL

/-- **Exercise I.(6.18), 6** (p. 50), the third statement. Let `G` be a compact Lie group, `L` a
closed subgroup and `𝔉` a family for `G`. The `L`-space `res_L E(𝔉)` is `L`-homotopy equivalent to
`E(𝔉 ∩ L)`. -/
theorem exercise_I_6_18_6_classifying (h𝔉 : IsIsotropyFamily 𝔉) (hL : IsClosed (L : Set G)) :
    Nonempty (EquivariantHomotopyEquiv L (FamilyClassifyingSpace 𝔉)
      (FamilyClassifyingSpace (subgroupTraceFamily 𝔉 L))) :=
  have := hG.isTopologicalGroup
  ⟨restrictClassifyingEquiv hG h𝔉.1 h𝔉.2 hL⟩

end Restriction

section Complexes

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {𝔉 : Set (Subgroup G)} {E : Type v}
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] (K : GCWComplex G (univ : Set E))

include hG K

/-- **Exercise I.(6.18), 7** (p. 50). Let `G` be a compact Lie group, `𝔉` a closed family and `E` a
`G`-complex with `Iso(E) ⊆ 𝔉`. Then `E` is `G`-homotopy equivalent to `E(𝔉)` if (and only if) `E^H`
is contractible for all `H ∈ 𝔉`. -/
theorem exercise_I_6_18_7 (h𝔉 : IsClosedFamily 𝔉) (hE : ∀ x : E, stabilizer G x ∈ 𝔉) :
    Nonempty (EquivariantHomotopyEquiv G E (FamilyClassifyingSpace 𝔉)) ↔
      ∀ H ∈ 𝔉, ContractibleSpace (fixedPoints H E) :=
  K.isFamilyClassifying_iff_of_le hG h𝔉 hE

/-- **Exercise I.(6.18), 7** (p. 50), for the families of Theorem (6.6). Let `G` be a compact Lie
group, `𝔉` a family which contains the intersections of two of its members, for instance an open
family, and `E` a `G`-complex with `Iso(E) ⊆ 𝔉`. Then `E` is `G`-homotopy equivalent to `E(𝔉)` if
and only if `E^H` is contractible for all `H ∈ 𝔉`. -/
theorem exercise_I_6_18_7_inter (h𝔉 : IsIsotropyFamily 𝔉)
    (hinter : ∀ H ∈ 𝔉, ∀ H' ∈ 𝔉, H ⊓ H' ∈ 𝔉) (hE : ∀ x : E, stabilizer G x ∈ 𝔉) :
    Nonempty (EquivariantHomotopyEquiv G E (FamilyClassifyingSpace 𝔉)) ↔
      ∀ H ∈ 𝔉, ContractibleSpace (fixedPoints H E) :=
  K.isFamilyClassifying_iff_of_inter hG h𝔉.1 hinter hE

end Complexes

end TomDieck
