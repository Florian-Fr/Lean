module

public import TopComb.MetricVolume.LipschitzImage
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# The Riemannian volume is determined by its elementary properties

Let `V` be a function that associates with every smooth Riemannian manifold `M` of dimension `n` a
Borel measure on `M`. Suppose that

* `V` is Lebesgue measure on `ℝⁿ`,
* `V` is monotone with respect to the metric: a diffeomorphism that does not increase distances does
  not increase volumes (`IsVolumeFunctional`), and
* `V` is local: the measure of a subset of an open set `U ⊆ M` is the same in `M` and in `U` with
  the restricted metric (`IsLocalFunctional`).

Then `V` is the Riemannian volume (`IsVolumeFunctional.eq_volume`), and the Riemannian volume has
these properties. The first two conditions alone do not suffice in positive dimension
(`exists_isVolumeFunctional_ne_volume`): monotonicity compares only manifolds that are
diffeomorphic.

For the proof, a chart that is isometric at a point `p` changes norms of tangent vectors near `p` by
at most a factor `c > 1`. Followed by a dilation with factor `c⁻¹` or `c`, it becomes a
diffeomorphism that does not increase distances, or whose inverse does not. So on small sets `V` is
Lebesgue measure in the chart up to the factor `cⁿ`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 5.5.6
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Filter Module TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold Topology ContDiff TauCeti Pointwise

namespace TopComb.MetricVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- A smooth Riemannian manifold of dimension `n`: a Hausdorff Lindelöf space with a smooth atlas
modelled on `ℝⁿ` (without boundary) and a smooth Riemannian metric. -/
structure RiemannianSpace (n : ℕ) where
  /-- The set of points. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [lindelofSpace : LindelofSpace carrier]
  [chartedSpace : ChartedSpace (𝔼 n) carrier]
  [isManifold : IsManifold (𝓡 n) ∞ carrier]
  [riemannianBundle : RiemannianBundle (fun x : carrier ↦ TangentSpace (𝓡 n) x)]
  [isContMDiff : IsContMDiffRiemannianBundle (𝓡 n) ∞ (𝔼 n)
    (fun x : carrier ↦ TangentSpace (𝓡 n) x)]

namespace RiemannianSpace

variable {n : ℕ}

instance : CoeSort (RiemannianSpace n) Type := ⟨carrier⟩

attribute [instance] topologicalSpace t2Space lindelofSpace chartedSpace isManifold riemannianBundle
  isContMDiff

variable (M : RiemannianSpace n)

instance : MeasurableSpace M := borel M

instance : BorelSpace M := ⟨rfl⟩

instance : IsManifold (𝓡 n) 1 M := .of_le (n := ∞) (by simp)

instance : IsContinuousRiemannianBundle (𝔼 n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)

instance : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (𝔼 n) M

instance : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M

/-- The Riemannian distance: the infimum of the lengths of curves. -/
noncomputable def distance (x y : M) : ℝ≥0∞ := riemannianEDist (𝓡 n) x y

/-- An open subset of a Riemannian manifold, with the restricted metric. Its distance is the infimum
of the lengths of curves in the subset. -/
noncomputable def openSubset (U : Opens M) : RiemannianSpace n where
  carrier := U

/-- The Euclidean space `ℝⁿ`. -/
noncomputable def euclidean (n : ℕ) : RiemannianSpace n where
  carrier := 𝔼 n

/-- The Riemannian volume, as a function of the Riemannian manifold. -/
noncomputable def volume : Measure M := riemannianVolume (𝓡 n) M

/-- The Riemannian volume does not depend on the way in which the Borel sets are given. -/
theorem _root_.TopComb.MetricVolume.riemannianVolume_apply_congr {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x)] [LindelofSpace X]
    (m₁ m₂ : MeasurableSpace X) (h₁ : @BorelSpace X _ m₁) (h₂ : @BorelSpace X _ m₂) (s : Set X) :
    (letI := m₁; riemannianVolume I X s) = (letI := m₂; riemannianVolume I X s) := by
  obtain rfl : m₁ = m₂ := h₁.measurable_eq.trans h₂.measurable_eq.symm
  rfl

/-- The Riemannian volume is the normalized Hausdorff measure of the Riemannian distance. -/
theorem volume_eq_euclideanHausdorffMeasure :
    letI : EMetricSpace M := .ofRiemannianMetric (𝓡 n) M
    M.volume = μHE[n] := by
  let : EMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  have h := riemannianVolume_eq_euclideanHausdorffMeasure (𝓡 n) M
  rwa [finrank_euclideanSpace_fin] at h

end RiemannianSpace

/-- The conditions on a function `V` that associates with every Riemannian manifold of dimension `n`
a Borel measure on it. -/
structure IsVolumeFunctional {n : ℕ} (V : ∀ M : RiemannianSpace n, Measure M) : Prop where
  /-- On `ℝⁿ` the functional is Lebesgue measure. -/
  euclidean (s : Set (𝔼 n)) (hs : MeasurableSet s) :
    V (.euclidean n) s = MeasureTheory.volume s
  /-- The functional is monotone: a diffeomorphism that does not increase distances does not
  increase volumes. -/
  mono {M N : RiemannianSpace n} (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hf : ∀ x y, N.distance (f x) (f y) ≤ M.distance x y) (s : Set M) (hs : MeasurableSet s) :
    V N (f '' s) ≤ V M s

/-- The functional `V` is *local*: the measure of a subset of an open set `U` is the same in the
manifold and in `U` with the restricted metric. -/
def IsLocalFunctional {n : ℕ} (V : ∀ M : RiemannianSpace n, Measure M) : Prop :=
  ∀ (M : RiemannianSpace n) (U : Opens M) (s : Set (M.openSubset U)), MeasurableSet s →
    V (M.openSubset U) s = V M (Subtype.val '' s)

namespace RiemannianSpace

variable {n : ℕ}

/-- The Riemannian volume is Lebesgue measure on `ℝⁿ` and is monotone. -/
theorem isVolumeFunctional_volume : IsVolumeFunctional (volume (n := n)) where
  euclidean s hs := by
    have := isContinuousRiemannianBundle_vectorSpace (𝔼 n)
    have h := riemannianVolume_eq_euclideanHausdorffMeasure (𝓡 n) (𝔼 n)
    rw [finrank_euclideanSpace_fin, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h
    rw [← h]
    exact riemannianVolume_apply_congr (𝓡 n) (𝔼 n) _ _ (@BorelSpace.mk _ _ (borel _) rfl)
      inferInstance s
  mono {M N} f hf s hs := by
    let : EMetricSpace M := .ofRiemannianMetric (𝓡 n) M
    let : EMetricSpace N := .ofRiemannianMetric (𝓡 n) N
    rw [volume_eq_euclideanHausdorffMeasure, volume_eq_euclideanHausdorffMeasure]
    have hL : LipschitzWith 1 f := fun x y ↦ by
      rw [ENNReal.coe_one, one_mul]
      exact hf x y
    simpa using (hL.lipschitzOnWith (s := s)).euclideanHausdorffMeasure_image_le n

/-- The Riemannian volume is local. -/
theorem isLocalFunctional_volume : IsLocalFunctional (volume (n := n)) := by
  intro M U s hs
  refine (riemannianVolume_image_of_inner_mfderiv (I := 𝓡 n) (I' := 𝓡 n)
    (M := M.openSubset U) (N := M) (Φ := (Subtype.val : U → M)) hs Subtype.val_injective.injOn
    fun x _ v w ↦ ?_).symm
  refine Eq.trans ?_ (Manifold.inner_tangentSpace_open (I := 𝓡 n) U x v w).symm
  exact congrArg (fun T ↦ inner ℝ (T v) (T w)) (Manifold.mfderiv_subtype_val (I := 𝓡 n) x)

/-- A smooth map between open submanifolds does not increase distances if its differential does not
increase norms. -/
theorem riemannianEDist_le_of_norm_mfderiv_le {M N : RiemannianSpace n} {U : Opens M} {W : Opens N}
    (θ : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ W) {Φ : M → N} (hΦ : ∀ x : U, (θ x : N) = Φ x)
    (hd : ∀ x : U, MDifferentiableAt (𝓡 n) (𝓡 n) Φ (x : M))
    (h : ∀ (x : U) (v : TangentSpace (𝓡 n) (x : M)), ‖mfderiv (𝓡 n) (𝓡 n) Φ (x : M) v‖ ≤ ‖v‖)
    (x y : U) : (N.openSubset W).distance (θ x) (θ y) ≤ (M.openSubset U).distance x y := by
  have hθ (x : U) (v : TangentSpace (𝓡 n) x) : ‖mfderiv (𝓡 n) (𝓡 n) θ x v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    have hcomp : (Subtype.val : W → N) ∘ θ = Φ ∘ (Subtype.val : U → M) := funext hΦ
    have h1 := mfderiv_comp x ((contMDiff_subtype_val (n := 1) (θ x)).mdifferentiableAt one_ne_zero)
      (θ.contMDiff.mdifferentiable (by simp) x)
    have h2 := mfderiv_comp x (hd x)
      ((contMDiff_subtype_val (I := 𝓡 n) (n := 1) x).mdifferentiableAt one_ne_zero)
    rw [NNReal.coe_one, one_mul, Manifold.norm_tangentSpace_open, Manifold.norm_tangentSpace_open]
    refine le_trans (le_of_eq ?_) (h x _)
    calc ‖Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) (θ x) (mfderiv (𝓡 n) (𝓡 n) θ x v)‖
        = ‖mfderiv (𝓡 n) (𝓡 n) ((Subtype.val : W → N) ∘ θ) x v‖ := by
          rw [h1, Manifold.mfderiv_subtype_val]
          rfl
      _ = ‖mfderiv (𝓡 n) (𝓡 n) (Φ ∘ (Subtype.val : U → M)) x v‖ :=
          congrArg (fun f : U → N ↦ ‖mfderiv (𝓡 n) (𝓡 n) f x v‖) hcomp
      _ = _ := by
          rw [h2, Manifold.mfderiv_subtype_val]
          rfl
  have := Manifold.riemannianEDist_le_mul (θ.contMDiff.of_le (by simp)) one_ne_zero hθ x y
  rwa [ENNReal.coe_one, one_mul] at this

variable {V : ∀ M : RiemannianSpace n, Measure M} {M : RiemannianSpace n}

/-- Preimages of Borel sets under continuous maps are Borel sets. -/
theorem measurableSet_borel_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {s : Set Y} (hs : MeasurableSet[borel Y] s) :
    MeasurableSet[borel X] (f ⁻¹' s) := by
  borelize X Y
  exact hf.measurable hs

/-- Images of Borel sets under open embeddings are Borel sets. -/
theorem measurableSet_borel_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) {s : Set X} (hs : MeasurableSet[borel X] s) :
    MeasurableSet[borel Y] (f '' s) := by
  borelize X Y
  exact hf.measurableEmbedding.measurableSet_image.2 hs

/-- Read in a partial diffeomorphism `Φ : M → ℝⁿ`, a local volume functional compares the measure of
a set with the Lebesgue measure of its image by a diffeomorphism of open subsets. -/
theorem exists_preimage_of_isVolumeFunctional (hV : IsVolumeFunctional V)
    (hloc : IsLocalFunctional V) (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞)
    {s : Set M} (hs : MeasurableSet s) (hsource : s ⊆ Φ.source) :
    ∃ t : Set (M.openSubset ⟨Φ.source, Φ.open_source⟩), MeasurableSet t ∧
      V (M.openSubset ⟨Φ.source, Φ.open_source⟩) t = V M s ∧
      MeasurableSet (α := (euclidean n).openSubset ⟨Φ.target, Φ.open_target⟩)
        (Φ.toDiffeomorphSourceTarget '' t) ∧
      V ((euclidean n).openSubset ⟨Φ.target, Φ.open_target⟩) (Φ.toDiffeomorphSourceTarget '' t) =
        MeasureTheory.volume (Φ '' s) := by
  let θ := Φ.toDiffeomorphSourceTarget
  let W : Opens (euclidean n) := ⟨Φ.target, Φ.open_target⟩
  let U : Opens M := ⟨Φ.source, Φ.open_source⟩
  let t : Set (M.openSubset U) := Subtype.val ⁻¹' s
  have ht : MeasurableSet t :=
    measurableSet_borel_preimage (continuous_subtype_val : Continuous (Subtype.val : U → M)) hs
  have htval : Subtype.val '' t = s :=
    Subset.antisymm (image_preimage_subset _ _) fun x hx ↦ ⟨⟨x, hsource hx⟩, hx, rfl⟩
  have hθt : MeasurableSet (α := (euclidean n).openSubset W) (θ '' t) :=
    measurableSet_borel_image θ.toHomeomorph.isOpenEmbedding ht
  have hθval : (Subtype.val : (euclidean n).openSubset W → 𝔼 n) '' (θ '' t) = Φ '' s := by
    refine (image_image _ _ _).trans ((image_congr fun x _ ↦
      Φ.toDiffeomorphSourceTarget_apply_coe x).trans ?_)
    exact (image_image Φ (Subtype.val : U → M) t).symm.trans (congrArg (Φ '' ·) htval)
  refine ⟨t, ht, ?_, hθt, ?_⟩
  · rw [hloc M U t ht]
    exact congrArg (V M) htval
  · rw [hloc (euclidean n) W _ hθt]
    refine (hV.euclidean _ ?_).trans (congrArg _ hθval)
    have h := measurableSet_borel_image W.isOpen.isOpenEmbedding_subtypeVal hθt
    exact (BorelSpace.measurable_eq (α := 𝔼 n)).ge _ h

/-- Volumes of images under a partial diffeomorphism to `ℝⁿ` that does not increase norms. -/
theorem volume_image_le_of_isVolumeFunctional (hV : IsVolumeFunctional V)
    (hloc : IsLocalFunctional V) (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞)
    (h : ∀ x ∈ Φ.source, ∀ v : TangentSpace (𝓡 n) x, ‖mfderiv (𝓡 n) (𝓡 n) Φ x v‖ ≤ ‖v‖)
    {s : Set M} (hs : MeasurableSet s) (hsource : s ⊆ Φ.source) :
    MeasureTheory.volume (Φ '' s) ≤ V M s := by
  obtain ⟨t, ht, h1, -, h2⟩ := exists_preimage_of_isVolumeFunctional hV hloc Φ hs hsource
  rw [← h1, ← h2]
  exact hV.mono (M := M.openSubset _) (N := (euclidean n).openSubset _) _
    (riemannianEDist_le_of_norm_mfderiv_le (N := euclidean n) _ (Φ := Φ)
      Φ.toDiffeomorphSourceTarget_apply_coe (fun x ↦ Φ.mdifferentiableAt (by simp) x.2)
      fun x v ↦ h x x.2 v) t ht

/-- If a partial diffeomorphism does not decrease norms, its inverse does not increase them. -/
theorem norm_mfderiv_symm_le (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞)
    (h : ∀ x ∈ Φ.source, ∀ v : TangentSpace (𝓡 n) x, ‖v‖ ≤ ‖mfderiv (𝓡 n) (𝓡 n) Φ x v‖)
    {y : 𝔼 n} (hy : y ∈ Φ.target) (w : TangentSpace (𝓡 n) y) :
    ‖mfderiv (𝓡 n) (𝓡 n) Φ.symm y w‖ ≤ ‖w‖ := by
  have hx : Φ.symm y ∈ Φ.source := Φ.map_target hy
  refine (h _ hx _).trans_eq ?_
  have hid : (Φ ∘ Φ.symm : 𝔼 n → 𝔼 n) =ᶠ[𝓝 y] id := by
    filter_upwards [Φ.open_target.mem_nhds hy] with z hz using Φ.right_inv hz
  have h4 : HasMFDerivAt (𝓡 n) (𝓡 n) (Φ ∘ Φ.symm : 𝔼 n → 𝔼 n) y
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) y)) :=
    (hasMFDerivAt_id y).congr_of_eventuallyEq hid
  have h5 := (Φ.mdifferentiableAt (by simp) hx).hasMFDerivAt.comp y
    (Φ.symm.mdifferentiableAt (by simp) hy).hasMFDerivAt
  have h6 := hasMFDerivAt_unique h5 h4
  rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
  exact congrArg (fun u : 𝔼 n ↦ ‖u‖) (DFunLike.congr_fun h6 w)

/-- Volumes of images under a partial diffeomorphism to `ℝⁿ` that does not decrease norms. -/
theorem le_volume_image_of_isVolumeFunctional (hV : IsVolumeFunctional V)
    (hloc : IsLocalFunctional V) (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞)
    (h : ∀ x ∈ Φ.source, ∀ v : TangentSpace (𝓡 n) x, ‖v‖ ≤ ‖mfderiv (𝓡 n) (𝓡 n) Φ x v‖)
    {s : Set M} (hs : MeasurableSet s) (hsource : s ⊆ Φ.source) :
    V M s ≤ MeasureTheory.volume (Φ '' s) := by
  obtain ⟨t, ht, h1, h3, h2⟩ := exists_preimage_of_isVolumeFunctional hV hloc Φ hs hsource
  rw [← h1, ← h2]
  have hbound (y : (⟨Φ.target, Φ.open_target⟩ : Opens (euclidean n)))
      (w : TangentSpace (𝓡 n) (y : euclidean n)) :
      ‖mfderiv (𝓡 n) (𝓡 n) (M := euclidean n) Φ.symm (y : euclidean n) w‖ ≤ ‖w‖ :=
    norm_mfderiv_symm_le Φ h y.2 w
  have h5 := hV.mono (M := (euclidean n).openSubset _) (N := M.openSubset _)
    Φ.toDiffeomorphSourceTarget.symm
    (riemannianEDist_le_of_norm_mfderiv_le (M := euclidean n) _ (Φ := Φ.symm)
      Φ.toDiffeomorphSourceTarget_symm_apply_coe
      (fun x ↦ Φ.symm.mdifferentiableAt (by simp) x.2) hbound) _ h3
  have h6 : Φ.toDiffeomorphSourceTarget.symm '' (Φ.toDiffeomorphSourceTarget '' t) = t :=
    Φ.toDiffeomorphSourceTarget.toEquiv.symm_image_image t
  exact (congrArg (V (M.openSubset _)) h6).symm.trans_le h5

/-- The preferred chart at `p` followed by a linear automorphism, as a partial diffeomorphism. -/
noncomputable def linearChart (M : RiemannianSpace n) (p : M) (L : 𝔼 n ≃L[ℝ] 𝔼 n) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞ where
  __ := ((chartAt (𝔼 n) p).trans L.toHomeomorph.toOpenPartialHomeomorph).toPartialEquiv
  open_source := ((chartAt (𝔼 n) p).trans L.toHomeomorph.toOpenPartialHomeomorph).open_source
  open_target := ((chartAt (𝔼 n) p).trans L.toHomeomorph.toOpenPartialHomeomorph).open_target
  contMDiffOn_toFun := by
    refine L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_chart (I := 𝓡 n)).mono ?_)
    simp
  contMDiffOn_invFun := by
    refine (contMDiffOn_chart_symm (I := 𝓡 n)).comp L.symm.contDiff.contMDiff.contMDiffOn ?_
    intro x hx
    simpa using hx

/-- The adapted chart at `p`, with values in `ℝⁿ`. -/
noncomputable def isometricChart (M : RiemannianSpace n) (p : M) : 𝔼 n ≃L[ℝ] 𝔼 n :=
  (adaptedEquiv (𝓡 n) p).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))).toContinuousLinearEquiv

/-- The chart at `p` that is isometric at `p`, followed by the multiplication by `a`. -/
noncomputable def scaledChart (M : RiemannianSpace n) (p : M) (a : ℝˣ) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞ :=
  linearChart M p ((isometricChart M p).trans (ContinuousLinearEquiv.smulLeft a))

/-- The norm of the differential of the scaled chart, in terms of the adapted chart. -/
theorem norm_mfderiv_scaledChart (M : RiemannianSpace n) {p x : M} (a : ℝˣ)
    (hx : x ∈ (chartAt (𝔼 n) p).source) (v : TangentSpace (𝓡 n) x) :
    ‖mfderiv (𝓡 n) (𝓡 n) (scaledChart M p a) x v‖ = |(a : ℝ)| *
      ‖mfderiv (𝓡 n) 𝓘(ℝ, 𝔼 (finrank ℝ (𝔼 n))) (adaptedChart (𝓡 n) p) x v‖ := by
  let T : 𝔼 (finrank ℝ (𝔼 n)) →L[ℝ] 𝔼 n :=
    (a : ℝ) • (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))).toContinuousLinearEquiv.toContinuousLinearMap
  have hT (w) : ‖T w‖ = |(a : ℝ)| * ‖w‖ := by
    simp [T, norm_smul]
  have hcomp : (scaledChart M p a : M → 𝔼 n) = T ∘ adaptedChart (𝓡 n) p := rfl
  have h := mfderiv_comp x (T.mdifferentiableAt (x := adaptedChart (𝓡 n) p x))
    (mdifferentiableAt_adaptedChart (I := 𝓡 n) hx)
  rw [ContinuousLinearMap.mfderiv_eq] at h
  rw [hcomp, h, norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
  exact hT _

/-- Near every point a local volume functional is, up to a factor close to one, the Lebesgue measure
in a chart that does not depend on the functional. -/
theorem exists_isVolumeFunctional_bounds (M : RiemannianSpace n) (p : M) {c : ℝ≥0} (hc : 1 < c) :
    ∃ U ∈ 𝓝 p, ∃ ψ : M → 𝔼 n, ∀ V : ∀ M : RiemannianSpace n, Measure M, IsVolumeFunctional V →
      IsLocalFunctional V → ∀ s ⊆ U, MeasurableSet s →
        V M s ≤ (c : ℝ≥0∞) ^ n * MeasureTheory.volume (ψ '' s) ∧
        MeasureTheory.volume (ψ '' s) ≤ (c : ℝ≥0∞) ^ n * V M s := by
  have hc' : (1 : ℝ) < c := hc
  have hc0 : (0 : ℝ) < c := one_pos.trans hc'
  let a : ℝˣ := Units.mk0 c hc0.ne'
  set U : Set M := interior ((chartAt (𝔼 n) p).source ∩ {x | (∀ v : TangentSpace (𝓡 n) x,
      ‖mfderiv (𝓡 n) 𝓘(ℝ, 𝔼 (finrank ℝ (𝔼 n))) (adaptedChart (𝓡 n) p) x v‖ ≤ c * ‖v‖) ∧
      ∀ v : TangentSpace (𝓡 n) x,
      ‖v‖ ≤ c * ‖mfderiv (𝓡 n) 𝓘(ℝ, 𝔼 (finrank ℝ (𝔼 n))) (adaptedChart (𝓡 n) p) x v‖}) with hUdef
  have hU : U ∈ 𝓝 p := interior_mem_nhds.2 (inter_mem (chart_source_mem_nhds _ p)
    ((eventually_norm_mfderiv_adaptedChart_le (I := 𝓡 n) p hc').and
      (eventually_norm_le_mfderiv_adaptedChart (I := 𝓡 n) p hc')))
  have hUo : IsOpen U := isOpen_interior
  have hUs : ∀ x ∈ U, x ∈ (chartAt (𝔼 n) p).source := fun x hx ↦ (interior_subset hx).1
  let Ψ : ℝˣ → PartialDiffeomorph (𝓡 n) (𝓡 n) M (𝔼 n) ∞ := fun b ↦
    (scaledChart M p b).restrOpen U hUo
  have hΨs (b : ℝˣ) : (Ψ b).source = U := by
    have h : (scaledChart M p b).source = (chartAt (𝔼 n) p).source := by
      simp [scaledChart, linearChart]
    rw [PartialDiffeomorph.restrOpen_source, h]
    exact inter_eq_right.2 hUs
  let ψ : M → 𝔼 n := fun x ↦ isometricChart M p (chartAt (𝔼 n) p x)
  have hvol (b : ℝˣ) (s : Set M) : MeasureTheory.volume (Ψ b '' s) =
      ENNReal.ofReal (|(b : ℝ)| ^ n) * MeasureTheory.volume (ψ '' s) := by
    have h : Ψ b '' s = (b : ℝ) • (ψ '' s) := by
      rw [← image_smul, image_image, PartialDiffeomorph.coe_restrOpen]
      rfl
    rw [h, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow]
  refine ⟨U, hU, ψ, fun V hV hloc s hs hsm ↦ ⟨?_, ?_⟩⟩
  · have h := le_volume_image_of_isVolumeFunctional hV hloc (Ψ a) (fun x hx v ↦ ?_) hsm
      (hs.trans (hΨs a).ge)
    · rw [hvol] at h
      refine h.trans_eq ?_
      rw [Units.val_mk0, abs_of_pos hc0, ENNReal.ofReal_pow hc0.le, ENNReal.ofReal_coe_nnreal]
    · rw [hΨs] at hx
      refine ((interior_subset hx).2.2 v).trans_eq ?_
      have h := norm_mfderiv_scaledChart M a (hUs x hx) v
      rw [Units.val_mk0, abs_of_pos hc0] at h
      rw [PartialDiffeomorph.coe_restrOpen]
      exact h.symm
  · have h := volume_image_le_of_isVolumeFunctional hV hloc (Ψ a⁻¹) (fun x hx v ↦ ?_) hsm
      (hs.trans (hΨs a⁻¹).ge)
    · rw [hvol] at h
      calc MeasureTheory.volume (ψ '' s)
          = (c : ℝ≥0∞) ^ n * (ENNReal.ofReal (|((a⁻¹ : ℝˣ) : ℝ)| ^ n) *
              MeasureTheory.volume (ψ '' s)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hc0.le,
              ← ENNReal.ofReal_mul (by positivity), ← mul_pow, Units.val_inv_eq_inv_val,
              Units.val_mk0, abs_of_pos (inv_pos.2 hc0), mul_inv_cancel₀ hc0.ne', one_pow,
              ENNReal.ofReal_one, one_mul]
        _ ≤ _ := by gcongr
    · rw [hΨs] at hx
      rw [PartialDiffeomorph.coe_restrOpen]
      refine (norm_mfderiv_scaledChart M a⁻¹ (hUs x hx) v).trans_le ?_
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, abs_of_pos (inv_pos.2 hc0),
        inv_mul_le_iff₀ hc0]
      exact (interior_subset hx).2.1 v

/-- A local volume functional is bounded by every other one. -/
theorem _root_.TopComb.MetricVolume.IsVolumeFunctional.le
    {V V' : ∀ M : RiemannianSpace n, Measure M}
    (hV : IsVolumeFunctional V) (hloc : IsLocalFunctional V) (hV' : IsVolumeFunctional V')
    (hloc' : IsLocalFunctional V') (M : RiemannianSpace n) : V M ≤ V' M := by
  refine measure_le_of_locally_le_pow (2 * n) fun c hc p ↦ ?_
  obtain ⟨U, hU, ψ, h⟩ := exists_isVolumeFunctional_bounds M p hc
  refine ⟨U, hU, fun s hs hsm ↦ ?_⟩
  calc V M s ≤ (c : ℝ≥0∞) ^ n * MeasureTheory.volume (ψ '' s) := (h V hV hloc s hs hsm).1
    _ ≤ (c : ℝ≥0∞) ^ n * ((c : ℝ≥0∞) ^ n * V' M s) := by
        gcongr
        exact (h V' hV' hloc' s hs hsm).2
    _ = _ := by ring

end RiemannianSpace

/-- **Uniqueness of the Riemannian volume.** A function that associates with every Riemannian
manifold of dimension `n` a Borel measure on it, is Lebesgue measure on `ℝⁿ`, is monotone with
respect to the metric and is local, is the Riemannian volume (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 5.5.6). -/
theorem IsVolumeFunctional.eq_volume {n : ℕ} {V : ∀ M : RiemannianSpace n, Measure M}
    (hV : IsVolumeFunctional V) (hloc : IsLocalFunctional V) (M : RiemannianSpace n) :
    V M = M.volume :=
  le_antisymm
    (hV.le hloc RiemannianSpace.isVolumeFunctional_volume
      RiemannianSpace.isLocalFunctional_volume M)
    (RiemannianSpace.isVolumeFunctional_volume.le RiemannianSpace.isLocalFunctional_volume
      hV hloc M)

/-- **Locality is not a consequence of the other conditions.** In every positive dimension there is
a volume functional that is not the Riemannian volume: it is the Riemannian volume on manifolds that
are diffeomorphic to `ℝⁿ` and twice the Riemannian volume on all others. -/
theorem exists_isVolumeFunctional_ne_volume {n : ℕ} (hn : 0 < n) :
    ∃ V : ∀ M : RiemannianSpace n, Measure M, IsVolumeFunctional V ∧
      ∃ M : RiemannianSpace n, V M ≠ M.volume := by
  classical
  have hvol := RiemannianSpace.isVolumeFunctional_volume (n := n)
  let V : ∀ M : RiemannianSpace n, Measure M := fun M ↦
    if Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝔼 n) then M.volume else (2 : ℝ≥0∞) • M.volume
  refine ⟨V, ⟨fun s hs ↦ ?_, fun {M N} f hf s hs ↦ ?_⟩, ?_⟩
  · have h : Nonempty (RiemannianSpace.euclidean n ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝔼 n) :=
      ⟨Diffeomorph.refl (𝓡 n) (𝔼 n) ∞⟩
    rw [← hvol.euclidean s hs]
    have h1 : V (.euclidean n) = (RiemannianSpace.euclidean n).volume := ite_eq_left h
    rw [h1]
  · by_cases h : Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝔼 n)
    · have h' : Nonempty (N ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝔼 n) := h.map f.symm.trans
      have h1 : V M = M.volume := ite_eq_left h
      have h2 : V N = N.volume := ite_eq_left h'
      rw [h1, h2]
      exact hvol.mono f hf s hs
    · have h' : ¬ Nonempty (N ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝔼 n) := fun h' ↦ h (h'.map f.trans)
      have h1 : V M = (2 : ℝ≥0∞) • M.volume := ite_eq_right h
      have h2 : V N = (2 : ℝ≥0∞) • N.volume := ite_eq_right h'
      rw [h1, h2, smul_apply, smul_apply]
      exact mul_le_mul_right (hvol.mono f hf s hs) 2
  · let i : Fin n := ⟨0, hn⟩
    let coord : 𝔼 n → ℝ := fun x ↦ x i
    have hcoord : Continuous coord := by fun_prop
    let U : Opens (RiemannianSpace.euclidean n) := ⟨{x | coord x ≠ 0}, hcoord.isOpen_preimage _
      isOpen_ne⟩
    let M := (RiemannianSpace.euclidean n).openSubset U
    let e (a : ℝ) : 𝔼 n := EuclideanSpace.single i a
    have he (a : ℝ) : coord (e a) = a := by simp [coord, e]
    have hM : ¬ Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝔼 n) := by
      rintro ⟨f⟩
      have hU : IsPreconnected {x : 𝔼 n | coord x ≠ 0} := by
        have h := isPreconnected_range (f := (Subtype.val : U → 𝔼 n) ∘ f.symm)
          (continuous_subtype_val.comp f.symm.continuous)
        have h' : range ((Subtype.val : U → 𝔼 n) ∘ f.symm) = {x : 𝔼 n | coord x ≠ 0} :=
          (f.symm.toEquiv.surjective.range_comp (Subtype.val : U → 𝔼 n)).trans Subtype.range_val
        exact h' ▸ h
      have h := hU.image coord hcoord.continuousOn
      have h0 : (0 : ℝ) ∈ coord '' {x : 𝔼 n | coord x ≠ 0} :=
        h.ordConnected.out ⟨e (-1), by simp [he], he _⟩ ⟨e 1, by simp [he], he _⟩
          ⟨by norm_num, by norm_num⟩
      obtain ⟨x, hx, hx0⟩ := h0
      exact hx hx0
    refine ⟨M, fun hVM ↦ ?_⟩
    have hV : V M = (2 : ℝ≥0∞) • M.volume := ite_eq_right hM
    let B : Set (𝔼 n) := Metric.ball (e 1) 1
    have hBU : B ⊆ {x | coord x ≠ 0} := by
      intro x hx h0
      have h2 : ‖(x - e 1) i‖ ≤ ‖x - e 1‖ := PiLp.norm_apply_le _ i
      have h3 : (x - e 1) i = -1 := by
        change coord x - coord (e 1) = -1
        rw [h0, he, zero_sub]
      rw [h3, norm_neg, norm_one] at h2
      exact absurd (mem_ball_iff_norm.1 hx) (not_lt.2 h2)
    let s : Set M := (Subtype.val : U → 𝔼 n) ⁻¹' B
    have hB : MeasurableSet[borel (𝔼 n)] B := by
      rw [← BorelSpace.measurable_eq (α := 𝔼 n)]
      exact measurableSet_ball
    have hs : MeasurableSet s :=
      RiemannianSpace.measurableSet_borel_preimage
        (continuous_subtype_val : Continuous (Subtype.val : U → 𝔼 n)) hB
    have hval : (Subtype.val : U → 𝔼 n) '' s = B :=
      Subset.antisymm (image_preimage_subset _ _) fun x hx ↦ ⟨⟨x, hBU hx⟩, hx, rfl⟩
    have hMs : M.volume s = MeasureTheory.volume B := by
      refine (RiemannianSpace.isLocalFunctional_volume _ U s hs).trans ?_
      exact (congrArg _ hval).trans (hvol.euclidean B measurableSet_ball)
    have h := congrArg (· s) (hV.symm.trans hVM)
    simp only [smul_apply, smul_eq_mul, hMs] at h
    have h0 : MeasureTheory.volume B ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
    have h1 : MeasureTheory.volume B ≠ ⊤ := measure_ball_lt_top.ne
    exact absurd ((ENNReal.mul_eq_right h0 h1).1 h) (by norm_num)

end TopComb.MetricVolume
