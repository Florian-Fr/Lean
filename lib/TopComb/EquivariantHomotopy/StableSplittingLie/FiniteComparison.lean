module

public import TopComb.EquivariantHomotopy.StableSplittingLie.SplittingTheorem

/-!
# The splitting maps of finite groups

For a finite group `G`, considered as a compact Lie group, the maps
`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` of `TopComb.weylSplittingLie` for the stable groups over the
continuous representations correspond to the maps `TopComb.weylSplitting` for the stable groups over
all representations (`TopComb.discreteEquiv_weylSplittingLie`). Here the tangent representation of
`G/NH` is zero, and the isomorphism (6.14) of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 149, is the isomorphism for finite groups. Hence Theorem II.(7.7) of the book for compact
Lie groups contains the theorem for finite groups (`TopComb.bijective_weylSplittingSum_iff`).
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

namespace TopComb

universe u v

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  [ChartedSpace M G] [LieGroup I ∞ G] [T2Space G] [Finite G] [CompactSpace G]

section Splitting

variable {H : Subgroup G} (A : NormalizerTangent I H) {T T' Q Y : Type*}
  [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀}
  [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T'] {t₀' : T'}
  {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  [TopologicalSpace Q] [MulAction (NormalizerQuotient H) Q]
  [ContinuousSMul (NormalizerQuotient H) Q] {q₀ : Q}
  {hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- The isomorphism (6.14) for a finite group, followed by the map of a pointed `N`-map
`c : Q → Y`. -/
theorem NormalizerTangent.discreteEquiv_wirthmuller [CompactSpace 𝒩]
    [ContinuousSMul 𝒩 (Inflated (weylProj H) Q)]
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (y : StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
      (Inflated.fix (φ := weylProj H) hq₀)) :
    StableClassesOver.discreteEquiv (StableClassesOver.mapHom (.id G t₀)
      (PointedInduced.extend hy₀ c) (StableClassesOver.wirthmullerCompactLie (hH := A.isClosed)
        (hx₀ := ht₀) A.norm_smul A.equiv_smul (StableClassesOver.mapHom (.id 𝒩 t₀)
          (originMap A.L (Inflated.fix (φ := weylProj H) hq₀)) y) : StableClassesOver
            (AdmissibleReps.continuous G) ht₀
            PointedInduced.smul_base) : StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
      StableClasses.map (.id G t₀) (PointedInduced.extend hy₀ c)
        (StableClasses.wirthmuller 𝒩 (hx₀ := ht₀) (StableClassesOver.discreteEquiv y)) := by
  rw [StableClassesOver.discreteEquiv_mapHom,
    StableClassesOver.discreteEquiv_wirthmullerCompactLie, StableClasses.wirthmullerEquiv_apply]
  rfl

variable (ht₀) in
/-- Inflation followed by the homomorphism of a pointed `N`-map `T → T'`. -/
def inflSource (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀')) :
    StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀ →+
      StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
        (Inflated.fix (φ := weylProj H) hq₀) :=
  (StableClassesOver.mapHom p (.id 𝒩 _)).comp (StableClassesOver.inflHom (weylProj H)
    (AdmissibleReps.continuous_le_comap_weylProj H))

omit [DiscreteTopology G] [T2Space G] [Finite G] [CompactSpace G] [ContinuousSMul G T]
  [ContinuousSMul (NormalizerQuotient H) Q] in
/-- The first step in the definition of the splitting maps is `TopComb.inflSource`, followed by the
map of the inclusion of the origin of `L`. -/
theorem inflOrigin_eq_inflSource (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    (StableClassesOver.inflOrigin (ht₀ := ht₀) A.L p z : StableClassesOver
      (AdmissibleReps.continuous 𝒩) (resFix 𝒩 ht₀)
        (suspBase A.L (Inflated.fix (φ := weylProj H) hq₀))) =
      StableClassesOver.mapHom (.id 𝒩 t₀)
        (originMap A.L (Inflated.fix (φ := weylProj H) hq₀)) (inflSource ht₀ p z) := by
  have h1 := StableClassesOver.mapHom_mapHom (hx₀' := resFix 𝒩 ht₀) (hx₀'' := resFix 𝒩 ht₀)
    (hy₀' := Inflated.fix (φ := weylProj H) hq₀)
    (hy₀'' := suspBase A.L (Inflated.fix (φ := weylProj H) hq₀)) p (.id 𝒩 _) (.id 𝒩 t₀)
      (originMap A.L (Inflated.fix (φ := weylProj H) hq₀)) (StableClassesOver.inflHom (weylProj H)
        (AdmissibleReps.continuous_le_comap_weylProj H) z)
  exact h1.symm

omit [T2Space G] [CompactSpace G] [ContinuousSMul G T]
  [ContinuousSMul (NormalizerQuotient H) Q] in
/-- For a finite group `TopComb.inflSource` is the inflation of the stable groups over all
representations, followed by the map induced by `p`. -/
theorem discreteEquiv_inflSource (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀
      (Inflated.of (weylProj H) t₀'))
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    StableClassesOver.discreteEquiv (inflSource ht₀ p z) = StableClasses.map p (.id 𝒩 _)
      (StableClasses.infl (weylProj H) (StableClassesOver.discreteEquiv z)) :=
  (StableClassesOver.toStableClasses_mapHom _ _ _).trans
    (congrArg _ (StableClassesOver.toStableClasses_inflHom _ _ z))

omit [DiscreteTopology G] [Finite G] in
/-- The splitting maps in terms of `TopComb.inflSource`. -/
theorem NormalizerTangent.splitting_eq_inflSource [CompactSpace 𝒩]
    [ContinuousSMul 𝒩 (Inflated (weylProj H) Q)]
    (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    (A.splitting p c z : StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
      StableClassesOver.mapHom (.id G t₀) (PointedInduced.extend hy₀ c)
        (StableClassesOver.wirthmullerCompactLie (hH := A.isClosed) (hx₀ := ht₀) A.norm_smul
          A.equiv_smul (StableClassesOver.mapHom (.id 𝒩 t₀)
            (originMap A.L (Inflated.fix (φ := weylProj H) hq₀)) (inflSource ht₀ p z)) :
              StableClassesOver (AdmissibleReps.continuous G) ht₀ PointedInduced.smul_base) :=
  (StableClassesOver.splittingLie_apply (hN := A.isClosed) A.norm_smul A.equiv_smul p c
    z).trans (by rw [inflOrigin_eq_inflSource A])

/-- For a finite group the maps `ω₀ᵂ(T'; Q) → ω₀ᴳ(T; Y)` over the continuous representations and
over all representations correspond. -/
theorem NormalizerTangent.discreteEquiv_splitting
    (p : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀'))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Y (Inflated.of (weylProj H) q₀) y₀)
    (z : StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hq₀) :
    StableClassesOver.discreteEquiv (A.splitting p c z :
      StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) =
        StableClasses.splitting p c (StableClassesOver.discreteEquiv z) := by
  have := A.compactSpace
  have := continuousSMul_inflated_weylProj (H := H) (Q := Q)
  rw [A.splitting_eq_inflSource, StableClasses.splitting_apply, ← discreteEquiv_inflSource]
  exact A.discreteEquiv_wirthmuller (hq₀ := hq₀) c _

end Splitting

section Weyl

variable {H : Subgroup G} (A : NormalizerTangent I H) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- **The splitting maps of a finite group**: for a finite group `G` the map
`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` of `TopComb.weylSplittingLie` corresponds to the map
`TopComb.weylSplitting`. -/
theorem discreteEquiv_weylSplittingLie (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    GradedStableClassesOver.discreteEquiv _ hx₀ n (weylSplittingLie A EW hx₀ n z) =
      weylSplitting H EW hx₀ n (GradedStableClassesOver.discreteEquiv _ _ n z) := by
  have : ContinuousSMul G ZeroSphere.{u} :=
    ⟨continuous_snd.congr fun p ↦ (ZeroSphere.smul_eq p.1 p.2).symm⟩
  have := A.continuousSMul_halfSmash EW hx₀
  match n with
  | .ofNat 0 => exact A.discreteEquiv_splitting _ _ z
  | .ofNat (n + 1) =>
    have := continuousSMul_trivialSuspension_of_compactGroup (ZeroSphere.fix.{u} G) (n + 1)
    exact A.discreteEquiv_splitting _ _ z
  | .negSucc n =>
    have := A.continuousSMul_sphereHalfSmash EW hx₀ (n + 1)
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀ (n + 1)
    exact A.discreteEquiv_splitting _ _ z

end Weyl

/-- For a finite group `G` the splitting theorem for compact Lie groups is the splitting theorem
`TopComb.bijective_weylSplittingSum`. -/
theorem bijective_weylSplittingSum_iff {J : Type*} [DecidableEq J] {H : J → Subgroup G}
    (A : ∀ j, NormalizerTangent I (H j)) {X : Type v} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (EW : J → Type u)
    [∀ j, TopologicalSpace (EW j)] [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
    [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)] (n : ℤ) :
    Function.Bijective (weylSplittingSumLie A hx₀ EW n) ↔
      Function.Bijective (weylSplittingSum (H := H) hx₀ EW n) := by
  refine ⟨fun h ↦ bijective_toAddMonoid_of_bijective (fun j ↦
      (GradedStableClassesOver.discreteEquiv _ _ n).toAddMonoidHom) (fun j ↦
        (GradedStableClassesOver.discreteEquiv _ _ n).bijective)
    (GradedStableClassesOver.discreteEquiv _ hx₀ n).toAddMonoidHom
    (GradedStableClassesOver.discreteEquiv _ hx₀ n).bijective
    (fun j z ↦ (discreteEquiv_weylSplittingLie (A j) (EW j) hx₀ n z).symm) h, fun h ↦
      bijective_toAddMonoid_of_bijective (fun j ↦
        (GradedStableClassesOver.discreteEquiv _ _ n).symm.toAddMonoidHom) (fun j ↦
          (GradedStableClassesOver.discreteEquiv _ _ n).symm.bijective)
    (GradedStableClassesOver.discreteEquiv _ hx₀ n).symm.toAddMonoidHom
    (GradedStableClassesOver.discreteEquiv _ hx₀ n).symm.bijective (fun j z ↦ ?_) h⟩
  refine (AddEquiv.eq_symm_apply _).2 ((discreteEquiv_weylSplittingLie (A j) (EW j) hx₀ n
    _).trans ?_)
  exact congrArg _ (AddEquiv.apply_symm_apply _ z)

end TopComb
