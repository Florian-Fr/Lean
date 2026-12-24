module

public import TopComb.EquivariantHomotopy.StableSplittingLie.FiniteComparison
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.StemSplittingLie

/-!
# The splitting of the ring `ω₀ᴳ` and the elements `x(f)` for finite groups

Let `G` be a finite group. The groups of stable maps over the continuous representations are the
groups over all representations (`TopComb.StableClassesOver.discreteEquiv`).

* `TopComb.LiePlusClasses.discreteEquiv_pointClass`: the elements `x(f) ∈ ω₀ᴳ(X⁺)` of the maps
  `f : G/H → X` which are defined for compact Lie groups are the elements `TopComb.pointClass`.
* `TopComb.toStableClasses_stemSplittingLie`: the splitting map `ζ_H : ω₀ᵂ(E⁺) → ω₀ᴳ` for compact
  Lie groups is the splitting map `TopComb.stemSplitting`.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.8, pp. 156–158.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped ContDiff Manifold

universe v

namespace TopComb

open AdmissibleReps StableClassesOver

section Points

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [DiscreteTopology G] [Finite G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The elements** `x(f)` **of a finite group**: for a finite group `G`, a subgroup `H` and a
point `x ∈ X^H` the element `x(f) = f_* tr_H(1)` of the map `f : G/H → X`, `gH ↦ g x`, corresponds
to the element `TopComb.pointClass`. -/
theorem LiePlusClasses.discreteEquiv_pointClass (H : Subgroup G) (hH : IsClosed (H : Set G))
    (x : X) (hx : x ∈ fixedSet H X) :
    StableClassesOver.discreteEquiv (LiePlusClasses.pointClass H hH x hx) =
      TopComb.pointClass.{0} H x hx := by
  obtain ⟨K, rfl⟩ : ∃ K : SubgroupSpace G, K.toSubgroup = H := ⟨.mk H hH, rfl⟩
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hH.isCompact
  let D := OrbitTangentData.some K
  have h0 := orbitPointClass_eq_pointClass (hH := hH) D.norm_smul D.map_smul x
    (fun h ↦ congrArg Sum.inl (hx h h.2))
  rw [← h0]
  let f : PointedEquivariantMap K.toSubgroup ZeroSphere.{0} (AddBasepoint X) (Sum.inr ())
      (Sum.inr ()) := ZeroSphere.toPoint (resFix K.toSubgroup AddBasepoint.smul_base) (Sum.inl x)
        fun h ↦ congrArg Sum.inl (hx h h.2)
  let u : StableClassesOver (continuous K.toSubgroup) (resFix K.toSubgroup (ZeroSphere.fix.{0} G))
      (resFix K.toSubgroup (ZeroSphere.fix.{0} G)) := ofMap _ _ _ (.id _ _)
  have h1 : (StableClassesOver.mapHom (.id _ _) f u : StableClassesOver (continuous K.toSubgroup)
      (resFix K.toSubgroup (ZeroSphere.fix.{0} G)) (resFix K.toSubgroup AddBasepoint.smul_base)) =
        ofMap _ _ _ f := mapHom_classOver _ _ _
  have h2 := mapHom_extend_wirthmullerCompactLie_originMap (hx₀ := ZeroSphere.fix.{0} G)
    (hH := hH) D.norm_smul D.map_smul (AddBasepoint.smul_base (G := G) (Z := X)) f u
  have h3 : discreteEquiv u = StableClasses.classOfMap _ _ (.id K.toSubgroup _) :=
    toStableClasses_ofMap _
  let l := (isOrbitPoint_quotient K.toSubgroup).lift (AddBasepoint.smul_base (G := G) (Z := X))
    (Sum.inl x) fun k hk ↦ congrArg Sum.inl (hx k hk)
  have h4 : PointedInduced.extend (AddBasepoint.smul_base (G := G) (Z := X)) f =
      l.comp (isOrbitPoint_quotient K.toSubgroup).ofInduced := by
    refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
    obtain ⟨⟨g, t⟩, rfl⟩ := PointedInduced.exists_mk_eq t
    refine (PointedInduced.extend_apply _ f g t).trans ?_
    rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · refine Eq.trans ?_ (congrArg l.1
        (IsOrbitPoint.ofInduced_mk.{0} (isOrbitPoint_quotient K.toSubgroup) g)).symm
      exact ((isOrbitPoint_quotient K.toSubgroup).lift_smul _ _ _ g).symm
    · refine Eq.trans ?_ (congrArg (l.comp (isOrbitPoint_quotient K.toSubgroup).ofInduced).1
        (PointedInduced.mk_basepoint g)).symm
      exact (l.comp (isOrbitPoint_quotient K.toSubgroup).ofInduced).2.symm
  refine (congrArg discreteEquiv ((congrArg (orbitTransferLie D.norm_smul D.map_smul)
    h1.symm).trans h2.symm)).trans ?_
  refine (discreteEquiv_mapHom _ _ _).trans ?_
  rw [discreteEquiv_wirthmullerCompactLie, h3, h4]
  rw [StableClasses.wirthmullerEquiv_apply]
  refine Eq.trans ?_ (congrArg (StableClasses.map (.id G _) l)
    (StableClasses.orbitExtension_apply (isOrbitPoint_quotient K.toSubgroup) _)).symm
  let i := PointedEquivariantMap.id G (Sum.inr () : ZeroSphere.{0})
  generalize StableClasses.wirthmuller (hx₀ := ZeroSphere.fix.{0} G) K.toSubgroup
    (StableClasses.classOfMap (resFix K.toSubgroup (ZeroSphere.fix.{0} G))
      (resFix K.toSubgroup (ZeroSphere.fix.{0} G)) (.id K.toSubgroup _)) = w
  exact (StableClasses.map_map (hx₀' := ZeroSphere.fix.{0} G) (hy₀' := AddBasepoint.smul_base)
    (hx₀'' := ZeroSphere.fix.{0} G) (hy₀'' := AddBasepoint.smul_base) i
      (isOrbitPoint_quotient K.toSubgroup).ofInduced i l w).symm

end Points

section Splitting

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] [DiscreteTopology G] [Finite G]
  {H : Subgroup G} (A : NormalizerTangent I H) (E : Type) [TopologicalSpace E]
  [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E]

/-- **The splitting maps of a finite group**: for a finite group `G` the map
`ζ_H : ω₀ᵂ(E⁺) → ω₀ᴳ`, `W = NH/H`, for compact Lie groups corresponds to the map
`TopComb.stemSplitting`. -/
theorem toStableClasses_stemSplittingLie (z : LiePlusClasses (NormalizerQuotient H) E) :
    toStableClasses (continuous G) _ _ (stemSplittingLie A E z) =
      stemSplitting H E (discreteEquiv z) := by
  refine (toStableClasses_mapHom _ _ _).trans ?_
  refine congrArg (StableClasses.map _ _) ?_
  refine (discreteEquiv_weylSplittingLie A E (ZeroSphere.fix.{0} G) (.ofNat 0) _).trans ?_
  exact congrArg (weylSplitting H E (ZeroSphere.fix.{0} G) (.ofNat 0) :
    StableClasses _ _ →+ _) (toStableClasses_mapHom _ _ z)

end Splitting

end TopComb
