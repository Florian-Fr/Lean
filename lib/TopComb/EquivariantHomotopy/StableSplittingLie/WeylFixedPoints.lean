module

public import TopComb.EquivariantHomotopy.StableSplittingLie.WeylSplittingLie

/-!
# The fixed points of the splitting maps

Let `H` be a closed subgroup of the compact Lie group `G`, `W = NH/H`, and let `X` be a pointed
Hausdorff `G`-space. The passage to the `H`-fixed points gives a map `ω_nᴳ(X) → ω_nᵂ(X^H)`
(`TopComb.weylFixedPoints`). If `W` acts freely on `EW`, then its composite with the splitting map
`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` is the homomorphism induced by the projection
`EW⁺ ∧ X^H → X^H` (`TopComb.weylFixedPoints_weylSplittingLie`). This enters in the proof of
Theorem II.(7.7) of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 153-155.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

namespace TopComb

universe u v

section Fixed

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  {x₀ : X}  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The fixed point map `ω₀ᴳ(T; Y) → ω₀ᵂ(T'; Y')` for models `T'` and `Y'` of the `H`-fixed points
of the pointed `G`-spaces `T` and `Y`. -/
def subgroupFixedPoints {T T' Y Y' : Type*} [TopologicalSpace T] [MulAction G T] {t₀ : T}
    (ht₀ : ∀ g : G, g • t₀ = t₀) [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T']
    {t₀' : T'} (ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀') [TopologicalSpace Y]
    [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀) [TopologicalSpace Y']
    [MulAction (NormalizerQuotient H) Y'] {y₀' : Y'}
    (hy₀' : ∀ w : NormalizerQuotient H, w • y₀' = y₀') (j : FixedModel (weylProj H) t₀' t₀)
    (i : FixedModel (weylProj H) y₀' y₀)
    (z : StableClassesOver (AdmissibleReps.continuous G) ht₀ hy₀) :
    StableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H)) ht₀' hy₀' :=
  StableClassesOver.fixedPoints ht₀' hy₀' (weylProj_surjective H)
    (AdmissibleReps.hasFixedReps_continuous (isOpenQuotientMap_weylProj H)) j i
      (StableClassesOver.resHomSubgroup (Subgroup.normalizer (H : Set G)) z)

/-- **The fixed point map** `ω_nᴳ(X) → ω_nᵂ(X^H)`, `W = NH/H`, `n ∈ ℤ`. -/
def weylFixedPoints : ∀ n : ℤ,
    GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀ n →
      GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
        (ZeroSphere.fix.{u} (NormalizerQuotient H)) (fixedBase_fix H hx₀) n
  | .ofNat 0 => subgroupFixedPoints H _ _ _ _ (SourceModel.zeroSphere.{u} H).model
      (fixedPointsModel H hx₀)
  | .ofNat (n + 1) => subgroupFixedPoints H (trivialBase (n + 1) (ZeroSphere.fix.{u} G))
      (trivialBase (n + 1) (ZeroSphere.fix.{u} (NormalizerQuotient H))) _ _
        ((SourceModel.zeroSphere.{u} H).sphere (n + 1) (ZeroSphere.fix _) (ZeroSphere.fix G)).model
          (fixedPointsModel H hx₀)
  | .negSucc n => subgroupFixedPoints H _ _ (trivialBase (n + 1) hx₀)
      (trivialBase (n + 1) (fixedBase_fix H hx₀)) (SourceModel.zeroSphere.{u} H).model
        ((FixedModel.sphere (weylProj H) (n + 1)).smashRes (fixedPointsModel H hx₀)
          onePoint_smul_infty onePoint_smul_infty (fixedBase_fix H hx₀) hx₀)

end Fixed

section Free

variable {W : Type*} [Group W] {E Y : Type*} [TopologicalSpace E] [MulAction W E]
  [TopologicalSpace Y] [MulAction W Y] {y₀ : Y} (hy₀ : ∀ w : W, w • y₀ = y₀)

/-- If `W` acts freely on `E`, then `W` acts freely on `E⁺ ∧ Y` outside the base point. -/
theorem HalfSmash.free (h : ∀ (w : W) (e : E), w • e = e → w = 1) (w : W) (q : HalfSmash E hy₀)
    (hq : w • q = q) : w = 1 ∨ q = Smash.base := by
  have h1 := SphereHalfSmash.free hy₀ 0 h w ((insertZeroSphere (HalfSmash.fix E hy₀)).1 q)
    (((insertZeroSphere (HalfSmash.fix E hy₀)).1.map_smul w q).symm.trans (congrArg _ hq))
  refine h1.imp_right fun h2 ↦ ?_
  exact (congrArg (deleteZeroSphere (HalfSmash.fix E hy₀)).1 h2).trans
    (deleteZeroSphere (HalfSmash.fix E hy₀)).2

/-- The base point of `E⁺ ∧ Y` is closed if the base point of `Y` is closed. -/
theorem HalfSmash.isClosed_base (h : IsClosed ({y₀} : Set Y)) :
    IsClosed ({Smash.base} : Set (HalfSmash E hy₀)) := by
  refine Smash.isClosed_base ?_ h
  have h1 := isClosedMap_inr (X := E) (Y := Unit) _ isClosed_univ
  rwa [image_univ, range_unique] at h1

end Free

section Splitting

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} (A : NormalizerTangent I H)
  (EW : Type u) [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW]
  [ContinuousSMul (NormalizerQuotient H) EW]
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- **The fixed points of the splitting maps**: if `W = NH/H` acts freely on `EW`, then the
composite of `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` with the fixed point map `ω_nᴳ(X) → ω_nᵂ(X^H)` is
induced by the projection `EW⁺ ∧ X^H → X^H`. -/
theorem weylFixedPoints_weylSplittingLie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hEW : ∀ (w : NormalizerQuotient H) (e : EW), w • e = e → w = 1)
    (n : ℤ) (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    weylFixedPoints H hx₀ n (weylSplittingLie A EW hx₀ n z) =
      GradedStableClassesOver.mapHom (.id _ _) (HalfSmash.proj (fixedBase_fix H hx₀) EW) n z := by
  have := A.compactSpace
  have := A.continuousSMul_halfSmash EW hx₀
  have : ContinuousSMul G ZeroSphere.{u} :=
    ⟨continuous_snd.congr fun p ↦ (ZeroSphere.smul_eq p.1 p.2).symm⟩
  match n with
  | .ofNat 0 =>
    exact StableClassesOver.fixedPoints_splittingLie (hN := A.isClosed) A.norm_smul A.equiv_smul hG
      hH (HalfSmash.isClosed_base _ isClosed_singleton) (HalfSmash.free _ hEW)
        (SourceModel.zeroSphere.{u} H).model (SourceModel.zeroSphere.{u} H).proj_toMap
          (fixedPointsModel H hx₀) (fun _ ↦ rfl) z
  | .ofNat (n + 1) =>
    have := continuousSMul_trivialSuspension_of_compactGroup (ZeroSphere.fix.{u} G) (n + 1)
    let s := (SourceModel.zeroSphere.{u} H).sphere (n + 1) (ZeroSphere.fix _) (ZeroSphere.fix G)
    refine (StableClassesOver.fixedPoints_splittingLie (hN := A.isClosed) A.norm_smul A.equiv_smul
      hG hH (HalfSmash.isClosed_base _ isClosed_singleton) (HalfSmash.free _ hEW)
        s.model s.proj_toMap (fixedPointsModel H hx₀)
          (c₀ := HalfSmash.proj (fixedBase_fix H hx₀) EW) (fun _ ↦ rfl) z).trans ?_
    exact congrArg (fun α ↦ StableClassesOver.mapHom α (HalfSmash.proj (fixedBase_fix H hx₀) EW) z)
      (repSmashMap_id (V := TrivialRep (NormalizerQuotient H) (n + 1))
        (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H))).symm
  | .negSucc n =>
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀ (n + 1)
    have := A.continuousSMul_sphereHalfSmash EW hx₀ (n + 1)
    refine StableClassesOver.fixedPoints_splittingLie (hN := A.isClosed) A.norm_smul A.equiv_smul
      hG hH (SphereHalfSmash.isClosed_base _ (fixedBase_fix H hx₀) (n + 1) isClosed_singleton)
        (SphereHalfSmash.free _ (n + 1) hEW) (SourceModel.zeroSphere.{u} H).model
          (SourceModel.zeroSphere.{u} H).proj_toMap _ (fun q ↦ ?_) z
    induction q using Smash.mk_induction with
    | h s q => cases s <;> rfl

end Splitting

end TopComb
