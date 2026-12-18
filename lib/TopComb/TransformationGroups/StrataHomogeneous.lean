module

public import TopComb.Dimension.ManifoldDimension
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TauCeti.Geometry.Lie.Subgroup.Quotient

/-!
# Dimensions of homogeneous spaces and of orbits

For a compact Lie group `G` (`TopologicalGroup.IsFiniteDimRealLieGroup`) and a closed subgroup
`K`, the homogeneous space `G ⧸ K` is locally Euclidean of a fixed dimension, its covering
dimension. These are the orbit dimensions `dim G(x) = dim G/G_x` of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), Section IV.3.

* `exists_isLocallyEuclideanAt_subgroup_quotient`: `K` and `G ⧸ K` are locally Euclidean of
  dimensions `a` and `b` with `a + b = dim G` (TauCeti's closed-subgroup theorem and quotient
  manifold charts);
* `exists_coveringDim_quotient_eq`: `dim G/K` is a natural number `b`, and `G ⧸ K` is locally
  Euclidean of dimension `b`;
* `coveringDim_quotient_eq_add`: for closed `K ≤ L`, `dim G/K = dim G/L + dim L/K`;
* `finite_quotient_iff_coveringDim_eq`: `L/K` is finite exactly when `dim G/K = dim G/L`;
* `coveringDim_orbit`: `dim G(x) = dim G/G_x`;
* `coveringDim_quotient_eq_finrank_sub`: for a Lie group structure `LieGroup I ∞ G`, the covering
  dimension of `G ⧸ K` is `dim 𝔤 - dim 𝔨`, the dimension of the model space minus that of the Lie
  algebra of `K` (the orbit dimension in terms of Lie algebras).
-/

@[expose] public section

noncomputable section

open Set Topology Module TopologicalSpace MulAction
open scoped Manifold ContDiff

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Dimensions of a closed subgroup and of its homogeneous space.** For a closed subgroup `K`
of a Lie group `G`, there are `a b : ℕ` such that `K` is locally Euclidean of dimension `a`,
`G ⧸ K` is locally Euclidean of dimension `b`, and `G` is locally Euclidean of dimension `a + b`
(TauCeti's closed-subgroup theorem, `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`, and charts
on `G ⧸ K`, `Subgroup.quotientChartedSpaceOfIsClosed`). -/
theorem exists_isLocallyEuclideanAt_subgroup_quotient
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    ∃ a b : ℕ, (∀ k : K, IsLocallyEuclideanAt k a) ∧
      (∀ q : G ⧸ K, IsLocallyEuclideanAt q b) ∧ ∀ g : G, IsLocallyEuclideanAt g (a + b) := by
  obtain ⟨hT2, n, cs, hlie⟩ := hG
  have := hT2
  let _ := cs
  have : LieGroup (𝓡 n) ∞ G := hlie
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓡 n) hK
  let _ := d.chartedSpace
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (𝓡 n) hK
  have hsum := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup (𝓡 n) K hK
  refine ⟨_, _,
    isLocallyEuclideanAt_of_chartedSpace (E := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 n)
      K).toSubmodule),
    isLocallyEuclideanAt_of_chartedSpace (E := Subgroup.QuotientModelSpace (𝓡 n) K), fun g => ?_⟩
  have := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) g
  rwa [← hsum, add_comm] at this

/-- Conjugate closed subgroups have homeomorphic homogeneous spaces. -/
theorem coveringDim_quotient_map_conj [IsTopologicalGroup G] (K : Subgroup G) (g : G) :
    coveringDim (G ⧸ K.map (MulAut.conj g).toMonoidHom) = coveringDim (G ⧸ K) := by
  refine (homogeneousEquivariantHomeomorph (H := K) (K := K.map (MulAut.conj g).toMonoidHom) g
    (fun k hk => ⟨k, hk, rfl⟩) fun k hk => ?_).toHomeomorph.coveringDim_congr.symm
  obtain ⟨k', hk', rfl⟩ := hk
  simpa [mul_assoc] using hk'

section Compact

variable [CompactSpace G]

/-- **The dimension of a homogeneous space.** For a closed subgroup `K` of a compact Lie group
`G`, the covering dimension of `G ⧸ K` is a natural number `b`, and every point of `G ⧸ K` is
locally Euclidean of dimension `b`. -/
theorem exists_coveringDim_quotient_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    ∃ b : ℕ, coveringDim (G ⧸ K) = b ∧ ∀ q : G ⧸ K, IsLocallyEuclideanAt q b := by
  obtain ⟨a, b, -, hb, -⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hG hK
  have := hG.isTopologicalGroup
  have : IsClosed (K : Set G) := hK
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := G ⧸ K) fun q => ⟨b, hb q⟩).1
  exact ⟨b, coveringDim_eq_of_forall_isLocallyEuclideanAt hb, hb⟩

/-- The covering dimension of a closed subgroup of a compact Lie group is a natural number `a`,
and every point of the subgroup is locally Euclidean of dimension `a`. -/
theorem exists_coveringDim_subgroup_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    ∃ a : ℕ, coveringDim K = a ∧ ∀ k : K, IsLocallyEuclideanAt k a := by
  obtain ⟨a, b, ha, -, -⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hG hK
  have := hG.t2Space
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := K) fun k => ⟨a, ha k⟩).1
  exact ⟨a, coveringDim_eq_of_forall_isLocallyEuclideanAt ha, ha⟩

/-- `K ⊓ L` as a subgroup of `L` is homeomorphic to `K` when `K ≤ L`. -/
def subgroupOfHomeomorph {K L : Subgroup G} (hKL : K ≤ L) : K.subgroupOf L ≃ₜ K where
  toFun x := ⟨((x : L) : G), x.2⟩
  invFun k := ⟨⟨k, hKL k.2⟩, k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The dimensions of `K`, `L`, `G ⧸ K`, `G ⧸ L` and `L ⧸ K` for closed subgroups `K ≤ L` of a
compact Lie group: `dim G/K = dim G/L + dim L/K`, all of them natural numbers, and `L ⧸ K` is
locally Euclidean of its dimension. -/
theorem exists_coveringDim_quotient_eq_add (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K L : Subgroup G} (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G)) (hKL : K ≤ L) :
    ∃ b c : ℕ, coveringDim (G ⧸ L) = b ∧ coveringDim (L ⧸ K.subgroupOf L) = c ∧
      coveringDim (G ⧸ K) = (b + c : ℕ) ∧
      ∀ q : L ⧸ K.subgroupOf L, IsLocallyEuclideanAt q c := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hL' := isFiniteDimRealLieGroup_subgroup_of_isClosed hG L hL
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have hK' : IsClosed (K.subgroupOf L : Set L) := hK.preimage continuous_subtype_val
  obtain ⟨aK, bK, haK, hbK, hK1⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hG hK
  obtain ⟨aL, bL, haL, hbL, hL1⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hG hL
  obtain ⟨aK', bK', haK', hbK', hK'1⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hL' hK'
  have e1 : aK + bK = aL + bL := (hK1 1).eq (hL1 1)
  have e2 : aK' + bK' = aL := (hK'1 1).eq (haL 1)
  have e3 : aK' = aK := (haK' 1).eq ((haK _).of_map
    (subgroupOfHomeomorph hKL).isOpenEmbedding)
  obtain ⟨b, hb, hbL'⟩ := exists_coveringDim_quotient_eq hG hL
  obtain ⟨c, hc, hcK'⟩ := exists_coveringDim_quotient_eq hL' hK'
  obtain ⟨d, hd, hdK⟩ := exists_coveringDim_quotient_eq hG hK
  have e4 : b = bL := (hbL' ((1 : G) : G ⧸ L)).eq (hbL _)
  have e5 : c = bK' := (hcK' ((1 : L) : L ⧸ K.subgroupOf L)).eq (hbK' _)
  have e6 : d = bK := (hdK ((1 : G) : G ⧸ K)).eq (hbK _)
  refine ⟨b, c, hb, hc, ?_, hcK'⟩
  rw [hd]
  congr 1
  omega

/-- **Dimension of homogeneous spaces in a tower.** For closed subgroups `K ≤ L` of a compact Lie
group `G`, `dim G/K = dim G/L + dim L/K`. -/
theorem coveringDim_quotient_eq_add (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K L : Subgroup G} (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G)) (hKL : K ≤ L) :
    coveringDim (G ⧸ K) = coveringDim (G ⧸ L) + coveringDim (L ⧸ K.subgroupOf L) := by
  obtain ⟨b, c, hb, hc, hbc, -⟩ := exists_coveringDim_quotient_eq_add hG hK hL hKL
  rw [hbc, hb, hc, Nat.cast_add]

/-- For closed subgroups `K ≤ L` of a compact Lie group `G`, `L ⧸ K` is finite exactly when
`dim G/K = dim G/L`; otherwise `dim G/L + 1 ≤ dim G/K`. -/
theorem finite_quotient_iff_coveringDim_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K L : Subgroup G} (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G)) (hKL : K ≤ L) :
    (Finite (L ⧸ K.subgroupOf L) ↔ coveringDim (G ⧸ K) = coveringDim (G ⧸ L)) ∧
      (¬ Finite (L ⧸ K.subgroupOf L) → coveringDim (G ⧸ L) + 1 ≤ coveringDim (G ⧸ K)) := by
  have := hG.isTopologicalGroup
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  obtain ⟨b, c, hb, -, hbc, hcK'⟩ := exists_coveringDim_quotient_eq_add hG hK hL hKL
  rw [hbc, hb]
  have key : Finite (L ⧸ K.subgroupOf L) ↔ c = 0 := by
    constructor
    · intro hfin
      by_contra hc
      have := infinite_of_isLocallyEuclideanAt (hcK' ((1 : L) : L ⧸ K.subgroupOf L))
        (Nat.pos_of_ne_zero hc)
      exact not_finite (L ⧸ K.subgroupOf L)
    · intro hc
      subst hc
      exact finite_of_forall_isLocallyEuclideanAt_zero hcK'
  refine ⟨key.trans ⟨fun h => by rw [h, add_zero], fun h => by exact_mod_cast
    (Nat.add_eq_left.1 (by exact_mod_cast h : b + c = b))⟩, fun h => ?_⟩
  have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.2 fun h' => h (key.2 h')
  exact_mod_cast Nat.add_le_add_left hc b

/-- **Orbit dimension in terms of Lie algebras.** For a compact Lie group `G` with a smooth
structure `LieGroup I ∞ G` modelled on `E` and a closed subgroup `K` with Lie algebra `𝔨`
(`TauCeti.Lie.lieSubalgebraOfSubgroup`), the covering dimension of `G ⧸ K` is
`dim E - dim 𝔨`. -/
theorem coveringDim_quotient_eq_finrank_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [ChartedSpace H G] [LieGroup I ∞ G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    coveringDim (G ⧸ K) =
      (finrank ℝ E -
        finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule : ℕ) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (K : Set G) := hK
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have h := fun q : G ⧸ K =>
    isLocallyEuclideanAt_of_chartedSpace (E := Subgroup.QuotientModelSpace I K) q
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := G ⧸ K) fun q => ⟨_, h q⟩).1
  rw [coveringDim_eq_of_forall_isLocallyEuclideanAt h]
  simp [Subgroup.QuotientModelSpace, ProperSMul.QuotientModelSpace]

end Compact

/-- **Orbit dimension.** For a compact group acting on a Hausdorff space, `dim G(x) = dim G/G_x`
(Proposition I.4.1 of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem coveringDim_orbit [CompactSpace G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [T2Space X] (x : X) :
    coveringDim (orbit G x) = coveringDim (G ⧸ stabilizer G x) :=
  (quotientStabilizerHomeomorphOrbit x).coveringDim_congr.symm

end TopComb
