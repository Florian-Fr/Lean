module

public import TopComb.FinslerVolume.EllipsoidVolumes
public import TopComb.FinslerVolume.HexagonNorm
public import TopComb.FinslerVolume.NormedSpaceMeasures
public import TopComb.FinslerVolume.Regions
public import TopComb.FinslerVolume.RiemannianMinimum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chapter 5, Section 5: Finsler volumes

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 5.5.3 and 5.5.4,
pp. 197–202.

* A norm on `ℝⁿ` is a seminorm `p` with `IsDefinite p`. Its closed unit ball is `p.closedBall 0 1`.
* A Finsler manifold `M : FinslerSpace n` is a smooth manifold of dimension `n` with a continuous
  family of norms on its tangent spaces.
* A Finsler volume functional `V` associates a Borel measure with every Finsler manifold of
  dimension `n`. It is Euclidean-compatible and monotone (`IsFinslerVolume`) and local
  (`IsLocalFinslerVolume`): the volume of a subset of an open set `U` is the same in `U` and in the
  manifold.
* `normVolumeOf V p` is the number `ν(p)`, the volume of `[0, 1]ⁿ` in the normed space `(ℝⁿ, p)`.
-/

@[expose] public section

open Bundle Set Metric MeasureTheory Manifold Module TopologicalSpace TopComb.FinslerVolume
open scoped ENNReal RealInnerProductSpace Manifold ContDiff

namespace MetricGeometry

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ### Volumes and norms -/

/-- **Proposition 5.5.11** (p. 198): let `U ⊆ ℝⁿ` be open and let `G x`, for `x ∈ U`, be norms on
`ℝⁿ` such that `G x v` is continuous in `(x, v)`. The volume of a measurable set `s ⊆ U` for this
Finsler structure is the integral of `ν(G x)` over `s`. -/
theorem proposition_5_5_11 {V : ∀ M : FinslerSpace n, Measure M} (hV : IsFinslerVolume V)
    (hloc : IsLocalFinslerVolume V) {U : Opens (𝔼 n)} {G : 𝔼 n → Seminorm ℝ (𝔼 n)}
    (hdef : ∀ x ∈ U, IsDefinite (G x))
    (hG : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ G z.1 z.2) (U ×ˢ univ)) {s : Set (𝔼 n)}
    (hs : MeasurableSet s) (hsU : s ⊆ U) :
    V (.region hdef hG) (Subtype.val ⁻¹' s : Set U) =
      ∫⁻ x in s, ENNReal.ofReal (normVolumeOf V (G x)) :=
  hV.apply_region hloc hdef hG hs hsU

/-- **Proposition 5.5.12** (p. 199): let `W` be translation-invariant measures on the normed spaces
of dimension `n` that are Euclidean-compatible, preserved by linear isometries, and monotone in the
norm (`IsNormedMeasureFamily`). There is exactly one local Finsler volume functional that has the
values `W` on normed spaces. A normed space `X` is written as `(ℝⁿ, p)` by a linear isometry `L`. -/
theorem proposition_5_5_12
    {W : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], @Measure X (borel X)}
    (hW : IsNormedMeasureFamily n W) :
    ∃! V : ∀ M : FinslerSpace n, Measure M, IsFinslerVolume V ∧ IsLocalFinslerVolume V ∧
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (L : 𝔼 n ≃L[ℝ] X)
        (p : Seminorm ℝ (𝔼 n)) (hp : IsDefinite p), (∀ v, ‖L v‖ = p v) →
        ∀ s : Set (𝔼 n), MeasurableSet s → V (.normed p hp) s = W X (L '' s) := by
  obtain ⟨V, hV, hloc, h⟩ := hW.exists_isFinslerVolume
  refine ⟨V, ⟨hV, hloc, h⟩, ?_⟩
  rintro V' ⟨hV', hloc', h'⟩
  refine hV'.eq_of_normed hloc' hV hloc fun p hp s hs ↦ ?_
  obtain ⟨X, _, _, L, hL⟩ := hp.exists_continuousLinearEquiv
  exact (h' X L p hp hL s hs).trans (h X L p hp hL s hs).symm

/-! ### Examples of Finsler volumes -/

/-- A Finsler volume functional that is described by the volume `c` of the sets `Q` with `R p Q` in
the normed spaces `(ℝⁿ, p)`. -/
def IsVolumeWith (R : Seminorm ℝ (𝔼 n) → Set (𝔼 n) → Prop) (c : ℝ)
    (V : ∀ M : FinslerSpace n, Measure M) : Prop :=
  IsFinslerVolume V ∧ IsLocalFinslerVolume V ∧
    ∀ (p : Seminorm ℝ (𝔼 n)) (hp : IsDefinite p) (Q : Set (𝔼 n)), R p Q →
      V (.normed p hp) Q = ENNReal.ofReal c

/-- The set `Q` is the image of the set `K` under a linear automorphism, it contains the unit ball
of `p`, and it has the smallest volume among these images. -/
def IsMinimalImage (K : Set (𝔼 n)) (p : Seminorm ℝ (𝔼 n)) (Q : Set (𝔼 n)) : Prop :=
  ∃ A : 𝔼 n →ₗ[ℝ] 𝔼 n, LinearMap.det A ≠ 0 ∧ Q = A '' K ∧ p.closedBall 0 1 ⊆ Q ∧
    ∀ A' : 𝔼 n →ₗ[ℝ] 𝔼 n, LinearMap.det A' ≠ 0 → p.closedBall 0 1 ⊆ A' '' K →
      volume.real Q ≤ volume.real (A' '' K)

/-- The set `Q` is the image of the set `K` under a linear map, it is contained in the unit ball of
`p`, and it has the largest volume among these images. -/
def IsMaximalImage (K : Set (𝔼 n)) (p : Seminorm ℝ (𝔼 n)) (Q : Set (𝔼 n)) : Prop :=
  ∃ A : 𝔼 n →ₗ[ℝ] 𝔼 n, Q = A '' K ∧ Q ⊆ p.closedBall 0 1 ∧
    ∀ A' : 𝔼 n →ₗ[ℝ] 𝔼 n, A' '' K ⊆ p.closedBall 0 1 → volume.real (A' '' K) ≤ volume.real Q

/-- The cube `[-1, 1]ⁿ`. -/
def symmetricCube (n : ℕ) : Set (𝔼 n) := {x | ∀ i, |x i| ≤ 1}

/-- The **comass** functional: an affine cube of smallest volume that contains the unit ball of a
norm has the volume `2ⁿ`. -/
def IsComass : (∀ M : FinslerSpace n, Measure M) → Prop :=
  IsVolumeWith (IsMinimalImage (symmetricCube n)) (2 ^ n)

/-- The **inscribed Riemannian volume**: an ellipsoid of largest volume in the unit ball of a norm
has the volume `αₙ` of the Euclidean unit ball. -/
def IsInscribedRiemannianVolume : (∀ M : FinslerSpace n, Measure M) → Prop :=
  IsVolumeWith (IsMaximalImage (closedBall 0 1)) (euclideanBallVolume n)

/-- The **circumscribed Riemannian volume**: an ellipsoid of smallest volume that contains the unit
ball of a norm has the volume `αₙ` of the Euclidean unit ball. -/
def IsCircumscribedRiemannianVolume : (∀ M : FinslerSpace n, Measure M) → Prop :=
  IsVolumeWith (IsMinimalImage (closedBall 0 1)) (euclideanBallVolume n)

/-- The functional for which the unit ball of a norm has the volume `αₙ` of the Euclidean unit
ball. -/
def IsUnitBallVolume : (∀ M : FinslerSpace n, Measure M) → Prop :=
  IsVolumeWith (fun p Q ↦ Q = p.closedBall 0 1) (euclideanBallVolume n)

/-- The **Holmes–Thompson volume**: the unit cube in `(ℝⁿ, p)` has the volume `mₙ(B*) / αₙ`, where
`B*` is the polar set of the unit ball of `p`. -/
def IsHolmesThompson (V : ∀ M : FinslerSpace n, Measure M) : Prop :=
  IsFinslerVolume V ∧ IsLocalFinslerVolume V ∧ ∀ p : Seminorm ℝ (𝔼 n), IsDefinite p →
    normVolumeOf V p = volume.real {x : 𝔼 n | ∀ y ∈ p.closedBall 0 1, ⟪x, y⟫ ≤ 1} /
      volume.real (closedBall (0 : 𝔼 n) 1)

private theorem symmetricCube_eq (n : ℕ) : symmetricCube n = (cubeNorm n).closedBall 0 1 := by
  ext x
  rw [Seminorm.mem_closedBall_zero]
  refine ⟨fun h ↦ ?_, fun h i ↦ (abs_apply_le_cubeNorm x i).trans h⟩
  exact (cubeNorm_le_iff zero_le_one).2 h

/-- For a volume of norms `ν`, sets `Q` that are determined up to their volume `v(p)`, and
`ν(p) v(p) = c`, the functional with density `ν` is the only one that gives `Q` the volume `c`. -/
private theorem isVolumeWith_iff {ν : Seminorm ℝ (𝔼 n) → ℝ} (hν : IsNormVolume ν) {c : ℝ}
    (hc : 0 < c) {R : Seminorm ℝ (𝔼 n) → Set (𝔼 n) → Prop}
    (hR : ∀ p, IsDefinite p → ∃ Q, R p Q)
    (hQ : ∀ p Q, IsDefinite p → R p Q → MeasurableSet Q ∧ ν p * volume.real Q = c)
    {V : ∀ M : FinslerSpace n, Measure M} :
    IsVolumeWith R c V ↔ V = fun M ↦ M.finsler.volume ν := by
  have hQ' (p : Seminorm ℝ (𝔼 n)) (Q : Set (𝔼 n)) (hp : IsDefinite p) (h : R p Q) :
      MeasurableSet Q ∧ volume Q ≠ 0 ∧ volume Q ≠ ⊤ ∧ ν p * volume.real Q = c := by
    obtain ⟨h1, h2⟩ := hQ p Q hp h
    have h3 : volume.real Q ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at h2
      exact hc.ne h2
    rw [Measure.real, ENNReal.toReal_ne_zero] at h3
    exact ⟨h1, h3.1, h3.2, h2⟩
  obtain ⟨V₀, h0, huniq⟩ := existsUnique_isFinslerVolume hν hR hQ'
  have h1 : IsVolumeWith R c fun M : FinslerSpace n ↦ M.finsler.volume ν := by
    refine ⟨isFinslerVolume_volume hν, isLocalFinslerVolume_volume hν, fun p hp Q h ↦ ?_⟩
    obtain ⟨h1, -, h3, h4⟩ := hQ' p Q hp h
    refine (volume_normed hν hp h1).trans ?_
    rw [← h4, ENNReal.ofReal_mul (hν.pos hp).le, Measure.real, ENNReal.ofReal_toReal h3]
  exact ⟨fun h ↦ (huniq V h).trans (huniq _ h1).symm, fun h ↦ h ▸ h1⟩

private theorem exists_isMinimalImage {q p : Seminorm ℝ (𝔼 n)} (hq : IsDefinite q)
    (hp : IsDefinite p) : ∃ Q, IsMinimalImage (q.closedBall 0 1) p Q := by
  obtain ⟨⟨A, hA, h1, h2⟩, h3⟩ := isLeast_volume_image hq hp
  exact ⟨_, A, hA, rfl, h1, fun A' hA' h ↦ h2 ▸ h3 ⟨A', hA', h, rfl⟩⟩

private theorem measurableSet_image {K : Set (𝔼 n)} (hK : IsCompact K) (A : 𝔼 n →ₗ[ℝ] 𝔼 n) :
    MeasurableSet (A '' K) :=
  (hK.image (LinearMap.continuous_of_finiteDimensional A)).measurableSet

private theorem isCompact_symmetricCube (n : ℕ) : IsCompact (symmetricCube n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [symmetricCube, ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  · obtain ⟨-, -, R, -, h⟩ := exists_ball_subset_closedBall (isDefinite_cubeNorm n)
    exact symmetricCube_eq n ▸ isBounded_closedBall.subset h

private theorem isComass_iff {V : ∀ M : FinslerSpace n, Measure M} :
    IsComass V ↔ V = fun M ↦ M.finsler.volume comassVolume := by
  refine isVolumeWith_iff isNormVolume_comassVolume (by positivity) (fun p hp ↦ ?_) ?_
  · rw [symmetricCube_eq]
    exact exists_isMinimalImage (isDefinite_cubeNorm n) hp
  · rintro p _ hp ⟨A, hA, rfl, h1, h2⟩
    refine ⟨measurableSet_image (isCompact_symmetricCube n) A, ?_⟩
    rw [symmetricCube_eq] at h1 h2 ⊢
    exact comassVolume_mul_volume_eq hp hA h1 h2

private theorem isInscribed_iff {V : ∀ M : FinslerSpace n, Measure M} :
    IsInscribedRiemannianVolume V ↔ V = fun M ↦ M.finsler.volume inscribedVolume := by
  refine isVolumeWith_iff isNormVolume_inscribedVolume (euclideanBallVolume_pos n)
    (fun p hp ↦ ?_) ?_
  · obtain ⟨⟨A, h1, h2⟩, h3⟩ := isGreatest_volume_image (IsDefinite.normSeminorm (𝔼 n)) hp
    rw [closedBall_normSeminorm_eq] at h1 h2 h3
    exact ⟨_, A, rfl, h1, fun A' h ↦ h2 ▸ h3 ⟨A', h, rfl⟩⟩
  · rintro p _ hp ⟨A, rfl, h1, h2⟩
    exact ⟨measurableSet_image (isCompact_closedBall _ _) A, inscribedVolume_mul_volume_eq hp h1 h2⟩

private theorem isCircumscribed_iff {V : ∀ M : FinslerSpace n, Measure M} :
    IsCircumscribedRiemannianVolume V ↔ V = fun M ↦ M.finsler.volume circumscribedVolume := by
  refine isVolumeWith_iff isNormVolume_circumscribedVolume (euclideanBallVolume_pos n)
    (fun p hp ↦ ?_) ?_
  · rw [← closedBall_normSeminorm_eq]
    exact exists_isMinimalImage (IsDefinite.normSeminorm (𝔼 n)) hp
  · rintro p _ hp ⟨A, hA, rfl, h1, h2⟩
    exact ⟨measurableSet_image (isCompact_closedBall _ _) A,
      circumscribedVolume_mul_volume_eq hp hA h1 h2⟩

private theorem isUnitBall_iff {V : ∀ M : FinslerSpace n, Measure M} :
    IsUnitBallVolume V ↔ V = fun M ↦ M.finsler.volume busemannVolume := by
  refine isVolumeWith_iff (R := fun p Q ↦ Q = p.closedBall 0 1) isNormVolume_busemannVolume
    (euclideanBallVolume_pos n) (fun p _ ↦ ⟨_, rfl⟩) ?_
  rintro p _ hp rfl
  refine ⟨?_, div_mul_cancel₀ _ (volume_closedBall_pos hp).ne'⟩
  have h : p.closedBall 0 1 = p ⁻¹' Iic 1 := by
    ext x
    rw [Seminorm.mem_closedBall_zero, mem_preimage, mem_Iic]
  exact h ▸ (isClosed_Iic.preimage hp.continuous).measurableSet

private theorem isHolmesThompson_iff {V : ∀ M : FinslerSpace n, Measure M} :
    IsHolmesThompson V ↔ V = fun M ↦ M.finsler.volume holmesThompsonVolume := by
  have hν := isNormVolume_holmesThompsonVolume (n := n)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine h1.eq_of_normVolumeOf h2 (isFinslerVolume_volume hν) (isLocalFinslerVolume_volume hν)
      fun p hp ↦ ?_
    rw [normVolumeOf_volume hν hp, h3 p hp]
    rfl
  · rintro rfl
    exact ⟨isFinslerVolume_volume hν, isLocalFinslerVolume_volume hν,
      fun p hp ↦ normVolumeOf_volume hν hp⟩

/-- **Example 5.5.14** (p. 200): the comass is a Finsler volume functional. Every unit ball is
contained in an affine cube `Q` of smallest volume, and there is exactly one functional for which
all these cubes have the volume `2ⁿ` in the normed space. -/
theorem example_5_5_14 (n : ℕ) :
    (∀ p : Seminorm ℝ (𝔼 n), IsDefinite p → ∃ Q, IsMinimalImage (symmetricCube n) p Q) ∧
      ∃! V : ∀ M : FinslerSpace n, Measure M, IsComass V := by
  refine ⟨fun p hp ↦ ?_, _, isComass_iff.2 rfl, fun V hV ↦ isComass_iff.1 hV⟩
  rw [symmetricCube_eq]
  exact exists_isMinimalImage (isDefinite_cubeNorm n) hp

/-- **Example 5.5.15** (p. 200): the inscribed Riemannian volume is a Finsler volume functional.
There is exactly one functional for which the ellipsoids of largest volume in the unit balls have
the volume `αₙ`. -/
theorem example_5_5_15 (n : ℕ) :
    ∃! V : ∀ M : FinslerSpace n, Measure M, IsInscribedRiemannianVolume V :=
  ⟨_, isInscribed_iff.2 rfl, fun _ hV ↦ isInscribed_iff.1 hV⟩

/-- **Example 5.5.15** (p. 200), equivalent definition: the inscribed Riemannian volume of the unit
cube in `(ℝⁿ, p)` is the smallest volume `|det L|` of the unit cube for a Euclidean norm
`x ↦ ‖L x‖` that is greater than or equal to `p`. -/
theorem example_5_5_15_euclideanNorms {V : ∀ M : FinslerSpace n, Measure M}
    (hV : IsInscribedRiemannianVolume V) {p : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p) :
    IsLeast {r | ∃ L : 𝔼 n →ₗ[ℝ] 𝔼 n, (∀ x, p x ≤ ‖L x‖) ∧ r = |LinearMap.det L|}
      (normVolumeOf V p) := by
  rw [isInscribed_iff.1 hV, normVolumeOf_volume isNormVolume_inscribedVolume hp]
  exact isLeast_inscribedVolume hp

/-- On manifolds with a continuous Riemannian metric every local Finsler volume functional is the
Riemannian volume. -/
theorem finslerVolume_eq_riemannianVolume {W : ∀ M : FinslerSpace n, Measure M}
    (hW : IsFinslerVolume W) (hloc : IsLocalFinslerVolume W) (M : Type) [TopologicalSpace M]
    [T2Space M] [LindelofSpace M] [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (𝔼 n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    W { carrier := M, finsler := .ofRiemannian n M } = TauCeti.riemannianVolume (𝓡 n) M :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  (hW.eq_volume hloc _).trans
    (FinslerStructure.volume_ofRiemannian (M := M) hW.isNormVolume_normVolumeOf)

/-- **Example 5.5.15** (p. 200), manifolds: the inscribed Riemannian volume of a Finsler manifold
`M` is the smallest Riemannian volume of a continuous Riemannian metric `Ψ` on `M` that is greater
than or equal to the given Finsler structure. The Riemannian volume is written as the value of an
arbitrary functional `W`, see `finslerVolume_eq_riemannianVolume`. -/
theorem example_5_5_15_manifolds {V W : ∀ M : FinslerSpace n, Measure M}
    (hV : IsInscribedRiemannianVolume V) (hW : IsFinslerVolume W) (hloc : IsLocalFinslerVolume W)
    (M : FinslerSpace n) :
    IsLeast {μ : Measure M | ∃ Ψ : FinslerStructure (𝔼 n) M, Ψ.IsRiemannian ∧
      (∀ x v, M.finsler.norm x v ≤ Ψ.norm x v) ∧ μ = W { M with finsler := Ψ }} (V M) := by
  have h := FinslerStructure.isLeast_volume_isRiemannian hW.isNormVolume_normVolumeOf M.finsler
  rw [isInscribed_iff.1 hV]
  convert h using 6
  exact and_congr_right fun _ ↦ by rw [hW.eq_volume hloc]

/-- **Example 5.5.15** (p. 200), the second variant: there is exactly one functional for which the
ellipsoids of smallest volume that contain the unit balls have the volume `αₙ`. It is the largest
Riemannian volume of a continuous Riemannian metric that is less than or equal to the given Finsler
structure. -/
theorem example_5_5_15_circumscribed (n : ℕ) :
    (∃! V : ∀ M : FinslerSpace n, Measure M, IsCircumscribedRiemannianVolume V) ∧
      ∀ V W : ∀ M : FinslerSpace n, Measure M, IsCircumscribedRiemannianVolume V →
        IsFinslerVolume W → IsLocalFinslerVolume W → ∀ M : FinslerSpace n,
          IsGreatest {μ : Measure M | ∃ Ψ : FinslerStructure (𝔼 n) M, Ψ.IsRiemannian ∧
            (∀ x v, Ψ.norm x v ≤ M.finsler.norm x v) ∧ μ = W { M with finsler := Ψ }} (V M) := by
  refine ⟨⟨_, isCircumscribed_iff.2 rfl, fun V hV ↦ isCircumscribed_iff.1 hV⟩,
    fun V W hV hW hloc M ↦ ?_⟩
  have h := FinslerStructure.isGreatest_volume_isRiemannian hW.isNormVolume_normVolumeOf M.finsler
  rw [isCircumscribed_iff.1 hV]
  convert h using 6
  exact and_congr_right fun _ ↦ by rw [hW.eq_volume hloc]

/-- **Example 5.5.16** (p. 200): the Holmes–Thompson volume, with `ν(p) = mₙ(B*) / αₙ`, is a
Finsler volume functional. -/
theorem example_5_5_16 (n : ℕ) : ∃! V : ∀ M : FinslerSpace n, Measure M, IsHolmesThompson V :=
  ⟨_, isHolmesThompson_iff.2 rfl, fun _ hV ↦ isHolmesThompson_iff.1 hV⟩

/-- **Example 5.5.16** (pp. 200–201), symplectic volume: let `φ` be a local parametrization of a
Finsler manifold, with the coordinates `(x, ξ)` of the cotangent bundle. The Holmes–Thompson volume
of `φ(s)` is `αₙ⁻¹` times the volume `dx dξ` of the set of the covectors `(x, ξ)` over `s` with norm
at most `1`. The number `Φ.read φ x v` is the norm of `dφₓ(v)`. -/
theorem example_5_5_16_symplectic {V : ∀ M : FinslerSpace n, Measure M} (hV : IsHolmesThompson V)
    (M : FinslerSpace n) {φ : 𝔼 n → M} {Ω s : Set (𝔼 n)} (hΩ : IsOpen Ω)
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) 1 φ Ω)
    (hd : ∀ x ∈ Ω, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ x)) (hinj : InjOn φ Ω)
    (hs : MeasurableSet s) (hsΩ : s ⊆ Ω) :
    V M (φ '' s) = (ENNReal.ofReal (volume.real (closedBall (0 : 𝔼 n) 1)))⁻¹ *
      (volume : Measure (𝔼 n)).prod volume
        {z : 𝔼 n × 𝔼 n | z.1 ∈ s ∧ ∀ v, ⟪z.2, v⟫ ≤ M.finsler.read φ z.1 v} := by
  have hset : {z : 𝔼 n × 𝔼 n | z.1 ∈ s ∧ ∀ v, ⟪z.2, v⟫ ≤ M.finsler.read φ z.1 v} =
      M.finsler.coBall φ s := by
    ext z
    refine and_congr_right fun hz ↦ ?_
    exact (mem_polarBall_iff (M.finsler.isDefinite_read (hd _ (hsΩ hz)))).symm
  rw [isHolmesThompson_iff.1 hV, hset]
  exact M.finsler.volume_holmesThompson_image hΩ hφ hd hinj hs hsΩ

/-- **Exercise 5.5.17** (p. 201): in every dimension `n ≥ 2` the functionals of the examples are
pairwise different. They differ on normed spaces. -/
theorem exercise_5_5_17 (hn : 2 ≤ n) {V : Fin 5 → ∀ M : FinslerSpace n, Measure M}
    (h0 : IsComass (V 0)) (h1 : IsInscribedRiemannianVolume (V 1))
    (h2 : IsCircumscribedRiemannianVolume (V 2)) (h3 : IsHolmesThompson (V 3))
    (h4 : IsUnitBallVolume (V 4)) {i j : Fin 5} (hij : i ≠ j) :
    ∃ (p : Seminorm ℝ (𝔼 n)) (hp : IsDefinite p), V i (.normed p hp) ≠ V j (.normed p hp) := by
  have hV (k : Fin 5) : V k = fun M ↦ M.finsler.volume (normVolumes n k) := by
    fin_cases k
    exacts [isComass_iff.1 h0, isInscribed_iff.1 h1, isCircumscribed_iff.1 h2,
      isHolmesThompson_iff.1 h3, isUnitBall_iff.1 h4]
  obtain ⟨p, hp, hne⟩ := normVolumes_pairwise_ne hn hij
  refine ⟨p, hp, fun h ↦ hne ?_⟩
  have key (k : Fin 5) : normVolumeOf (V k) p = normVolumes n k p := by
    rw [hV k]
    exact normVolumeOf_volume (isNormVolume_normVolumes n k) hp
  rw [← key i, ← key j, normVolumeOf, normVolumeOf, dite_eq_left hp, dite_eq_left hp, h]

/-- **Exercise 5.5.17** (p. 201), dimension at most one: there is only one local Finsler volume
functional. -/
theorem exercise_5_5_17_dimension_one (hn : n ≤ 1) {V V' : ∀ M : FinslerSpace n, Measure M}
    (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V) (hV' : IsFinslerVolume V')
    (hloc' : IsLocalFinslerVolume V') : V = V' :=
  hV.eq_of_normVolumeOf hloc hV' hloc' fun _ hp ↦
    IsNormVolume.eq_of_le_one hn hV.isNormVolume_normVolumeOf hV'.isNormVolume_normVolumeOf hp

/-- **Theorem 5.5.18** (p. 201): two Euclidean-compatible, monotone and local Finsler volume
functionals `V` and `V'` satisfy `V(s) ≤ n^{3n/2} V'(s)` for all subsets of Finsler manifolds of
dimension `n`. -/
theorem theorem_5_5_18 {V V' : ∀ M : FinslerSpace n, Measure M} (hV : IsFinslerVolume V)
    (hloc : IsLocalFinslerVolume V) (hV' : IsFinslerVolume V') (hloc' : IsLocalFinslerVolume V')
    (M : FinslerSpace n) (s : Set M) :
    V M s ≤ ENNReal.ofReal ((n : ℝ) ^ (3 * n / 2 : ℝ)) * V' M s := by
  refine (hV.le_sqrt_pow_mul hloc hV' hloc' M s).trans ?_
  gcongr
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- **Theorem 5.5.18** (p. 201), with a smaller factor: `V(s) ≤ n^{n/2} V'(s)`. For the comparison
of the inscribed with the circumscribed Riemannian volume in the normed space with the norm
`max |xᵢ|` there is equality. -/
theorem theorem_5_5_18_sharp :
    (∀ V V' : ∀ M : FinslerSpace n, Measure M, IsFinslerVolume V → IsLocalFinslerVolume V →
      IsFinslerVolume V' → IsLocalFinslerVolume V' → ∀ (M : FinslerSpace n) (s : Set M),
        V M s ≤ ENNReal.ofReal (√n ^ n) * V' M s) ∧
    ∀ V V' : ∀ M : FinslerSpace n, Measure M, IsInscribedRiemannianVolume V →
      IsCircumscribedRiemannianVolume V' →
        normVolumeOf V (cubeNorm n) = √n ^ n * normVolumeOf V' (cubeNorm n) := by
  refine ⟨fun V V' hV hloc hV' hloc' M s ↦ hV.le_sqrt_pow_mul hloc hV' hloc' M s,
    fun V V' hV hV' ↦ ?_⟩
  rw [isInscribed_iff.1 hV, isCircumscribed_iff.1 hV',
    normVolumeOf_volume isNormVolume_inscribedVolume (isDefinite_cubeNorm n),
    normVolumeOf_volume isNormVolume_circumscribedVolume (isDefinite_cubeNorm n)]
  exact inscribedVolume_cubeNorm_eq_mul n

end MetricGeometry
