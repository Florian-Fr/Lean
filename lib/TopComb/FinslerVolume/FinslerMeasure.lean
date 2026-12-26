module

public import TopComb.FinslerVolume.FinslerStructure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TopComb.MetricVolume.HausdorffVolume

/-!
# The measure of a Finsler structure for a volume of norms

Let `ν` be a volume of norms on `ℝⁿ` (`IsNormVolume`) and `Φ` a Finsler structure on a smooth
`n`-dimensional manifold `M`. There is a Borel measure `Φ.volume ν` on `M` such that in every local
parametrization `φ`

`vol(φ(s)) = ∫_s ν(Φ ∘ dφ_x) dx`

(`FinslerStructure.volume_image`). For the proof the measure is constructed with the density
`ν(Φ_x)`, computed in orthonormal bases, with respect to the volume of an auxiliary Riemannian
metric.

Maps whose differentials do not increase norms do not increase these measures
(`FinslerStructure.volume_image_le`), and maps whose differentials do not decrease norms do not
decrease them (`FinslerStructure.le_volume_image`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 5.5.3
-/

@[expose] public section

open Bundle Manifold TauCeti MeasureTheory Set Filter Module
open scoped ENNReal NNReal Manifold Topology ContDiff

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {ν : Seminorm ℝ (𝔼 n) → ℝ}

/-- The volume of a norm on `ℝⁿ` that is induced from an inner product space `V` with a further
norm `q`: it is the product of the norm determinant of the map and the volume of `q` in
orthonormal coordinates. -/
theorem IsNormVolume.comp_eq_normDet_mul (hν : IsNormVolume ν) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {q : Seminorm ℝ V} (hq : IsDefinite q) (O : 𝔼 n ≃ₗᵢ[ℝ] V)
    {f : 𝔼 n →ₗ[ℝ] V} (hf : Function.Injective f) :
    ν (q.comp f) = f.normDet * ν (q.comp (O : 𝔼 n ≃ₗ[ℝ] V).toLinearMap) := by
  let g : 𝔼 n →ₗ[ℝ] 𝔼 n := (O.symm : V ≃ₗ[ℝ] 𝔼 n).toLinearMap ∘ₗ f
  have : FiniteDimensional ℝ V := (O : 𝔼 n ≃ₗ[ℝ] V).finiteDimensional
  have hfg : (O : 𝔼 n ≃ₗ[ℝ] V).toLinearMap ∘ₗ g = f := by
    ext1 x
    exact O.apply_symm_apply (f x)
  have hg : Function.Injective g := O.symm.injective.comp hf
  have hdet : LinearMap.det g ≠ 0 :=
    (LinearMap.isUnit_iff_isUnit_det g).1 ((LinearMap.isUnit_iff_ker_eq_bot g).2
      (LinearMap.ker_eq_bot.2 hg)) |>.ne_zero
  have h1 : f.normDet = |LinearMap.det g| := by
    have h2 := LinearMap.normDet_comp_of_finrank_eq g (O : 𝔼 n ≃ₗ[ℝ] V).toLinearMap
      rfl
    rw [hfg, LinearMap.normDet_eq_abs_det] at h2
    have h3 : (O : 𝔼 n ≃ₗ[ℝ] V).toLinearMap.normDet = 1 := O.toLinearIsometry.normDet_eq_one
    simpa [h3] using h2
  have h2 := hν.comp (p := q.comp (O : 𝔼 n ≃ₗ[ℝ] V).toLinearMap) (hq.comp O.injective) hdet
  rw [h1, ← h2]
  refine congrArg ν (Seminorm.ext fun x ↦ ?_)
  exact congrArg q (DFunLike.congr_fun hfg x).symm

namespace FinslerStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

/-- There is a measure on `M` that is given in all local parametrizations by the density
`ν(Φ ∘ dφ)`. -/
theorem exists_volume (hν : IsNormVolume ν) (Φ : FinslerStructure (𝔼 n) M) :
    ∃ μ : Measure M, ∀ (φ : 𝔼 n → M) (s : Set (𝔼 n)), MeasurableSet s → InjOn φ s →
      (∀ x ∈ s, MDifferentiableAt (𝓡 n) (𝓡 n) φ x) →
      (∀ x ∈ s, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ x)) →
      μ (φ '' s) = ∫⁻ x in s, ENNReal.ofReal (ν (Φ.read φ x)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (𝔼 n) M
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡 n) (n := 0) (F := 𝔼 n)
    (E := fun x : M ↦ TangentSpace (𝓡 n) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (𝔼 n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := 0)
  have hO (x : M) : Nonempty (𝔼 n ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) x) := by
    have h : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin (𝕜 := ℝ)
    have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) := inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
    exact ⟨((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (finCongr h)).repr.symm⟩
  let O : ∀ x : M, 𝔼 n ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) x := fun x ↦ (hO x).some
  let d : M → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (ν ((Φ.norm x).comp (O x : 𝔼 n ≃ₗ[ℝ] TangentSpace (𝓡 n) x).toLinearMap))
  refine ⟨(riemannianVolume (𝓡 n) M).withDensity d, fun φ s hs hinj hφ hd ↦ ?_⟩
  have himage : MeasurableSet (φ '' s) := MeasurableSet.image_of_continuousOn_injOn_chartedSpace
    (𝔼 n) (𝔼 n) hs (fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt) hinj
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n) rfl hs hinj hφ d
  rw [withDensity_apply _ himage, h1, b.addHaar_eq_volume]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  have h2 := hν.comp_eq_normDet_mul (Φ.definite (φ x)) (O (φ x))
    (f := (mfderiv (𝓡 n) (𝓡 n) φ x).toLinearMap) (hd x hx)
  have h3 := ENNReal.ofReal_mul (q := ν ((Φ.norm (φ x)).comp
      (O (φ x) : 𝔼 n ≃ₗ[ℝ] TangentSpace (𝓡 n) (φ x)).toLinearMap))
    (LinearMap.normDet_nonneg (U := 𝔼 n) (mfderiv (𝓡 n) (𝓡 n) φ x).toLinearMap)
  rw [riemannianJacobian_eq_normDet]
  exact h3.symm.trans (congrArg ENNReal.ofReal h2.symm)

open Classical in
/-- The measure of a Finsler structure for the volume of norms `ν`. In local parametrizations it has
the density `ν(Φ ∘ dφ)`, see `FinslerStructure.volume_image`. -/
noncomputable def volume (Φ : FinslerStructure (𝔼 n) M) (ν : Seminorm ℝ (𝔼 n) → ℝ) : Measure M :=
  if hν : IsNormVolume ν then (Φ.exists_volume hν).choose else 0

/-- **The coordinate formula for the volume**: `vol(φ(s)) = ∫_s ν(Φ ∘ dφ_x) dx`. -/
theorem volume_image (hν : IsNormVolume ν) (Φ : FinslerStructure (𝔼 n) M) {φ : 𝔼 n → M}
    {s : Set (𝔼 n)} (hs : MeasurableSet s) (hinj : InjOn φ s)
    (hφ : ∀ x ∈ s, MDifferentiableAt (𝓡 n) (𝓡 n) φ x)
    (hd : ∀ x ∈ s, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ x)) :
    Φ.volume ν (φ '' s) = ∫⁻ x in s, ENNReal.ofReal (ν (Φ.read φ x)) := by
  rw [volume, dite_eq_left hν]
  exact (Φ.exists_volume hν).choose_spec φ s hs hinj hφ hd

/-- Preimages of measurable sets in the chart at a point are measurable. -/
theorem measurableSet_chartAt_image {X : Type*} [TopologicalSpace X] [ChartedSpace (𝔼 n) X]
    [MeasurableSpace X] [BorelSpace X] (p : X) {s : Set X} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt (𝔼 n) p).source) : MeasurableSet (chartAt (𝔼 n) p '' s) := by
  set ψ := chartAt (𝔼 n) p
  rw [ψ.image_eq_target_inter_inv_preimage hsub]
  have h := ψ.continuousOn_symm.domRestrict.measurable hs
  have h2 := ψ.open_target.measurableSet.subtype_image h
  convert h2 using 1
  ext x
  simp [and_comm]

section Maps

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (𝔼 n) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [LindelofSpace N] [MeasurableSpace N] [BorelSpace N]

/-- The volumes of a small set and of its image, as integrals over the same set of `ℝⁿ`. -/
theorem volume_eq_lintegral_chartAt (hν : IsNormVolume ν) (Φ : FinslerStructure (𝔼 n) M)
    (Ψ : FinslerStructure (𝔼 n) N) {f : M → N} (hf : MDifferentiable (𝓡 n) (𝓡 n) f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) (p : M)
    {s : Set M} (hs : MeasurableSet s) (hsub : s ⊆ (chartAt (𝔼 n) p).source) :
    Φ.volume ν s = ∫⁻ z in chartAt (𝔼 n) p '' s,
        ENNReal.ofReal (ν (Φ.read (chartAt (𝔼 n) p).symm z)) ∧
      Ψ.volume ν (f '' s) = ∫⁻ z in chartAt (𝔼 n) p '' s,
        ENNReal.ofReal (ν (Ψ.read (f ∘ (chartAt (𝔼 n) p).symm) z)) ∧
      ∀ z ∈ chartAt (𝔼 n) p '' s, IsDefinite (Φ.read (chartAt (𝔼 n) p).symm z) ∧
        IsDefinite (Ψ.read (f ∘ (chartAt (𝔼 n) p).symm) z) ∧
        ∀ v, ∃ w, Φ.read (chartAt (𝔼 n) p).symm z v = Φ.norm ((chartAt (𝔼 n) p).symm z) w ∧
          Ψ.read (f ∘ (chartAt (𝔼 n) p).symm) z v =
            Ψ.norm (f ((chartAt (𝔼 n) p).symm z)) (mfderiv (𝓡 n) (𝓡 n) f _ w) := by
  set ψ := chartAt (𝔼 n) p
  have ht : MeasurableSet (ψ '' s) := measurableSet_chartAt_image p hs hsub
  have htt : ψ '' s ⊆ ψ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact ψ.map_source (hsub hx)
  have himage : ψ.symm '' (ψ '' s) = s := ψ.symm_image_image_of_subset_source hsub
  have hinj' : InjOn ψ.symm (ψ '' s) := ψ.symm.injOn.mono htt
  have hφ : ∀ z ∈ ψ '' s, MDifferentiableAt (𝓡 n) (𝓡 n) ψ.symm z := fun z hz ↦
    mdifferentiableAt_atlas_symm (chart_mem_atlas (𝔼 n) p) (htt hz)
  have hφd : ∀ z ∈ ψ '' s, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ.symm z) := fun z hz ↦
    injective_mfderiv_chartAt_symm p (htt hz)
  have hcomp : ∀ z ∈ ψ '' s, mfderiv (𝓡 n) (𝓡 n) (f ∘ ψ.symm) z =
      (mfderiv (𝓡 n) (𝓡 n) f (ψ.symm z)).comp (mfderiv (𝓡 n) (𝓡 n) ψ.symm z) := fun z hz ↦
    mfderiv_comp z (hf _) (hφ z hz)
  have hcd : ∀ z ∈ ψ '' s, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (f ∘ ψ.symm) z) :=
    fun z hz ↦ by
      rw [hcomp z hz]
      exact (hd _).comp (hφd z hz)
  refine ⟨?_, ?_, fun z hz ↦ ⟨Φ.isDefinite_read (hφd z hz), Ψ.isDefinite_read (hcd z hz),
    fun v ↦ ⟨mfderiv (𝓡 n) (𝓡 n) ψ.symm z v, rfl, ?_⟩⟩⟩
  · rw [← Φ.volume_image hν ht hinj' hφ hφd, himage]
  · rw [← Ψ.volume_image hν ht (hinj.injOn.comp hinj' fun _ _ ↦ mem_univ _)
      (fun z hz ↦ (hf _).comp z (hφ z hz)) hcd, image_comp, himage]
  · rw [read_apply, hcomp z hz]
    rfl

/-- A map whose differentials do not increase norms does not increase volumes. -/
theorem volume_image_le (hν : IsNormVolume ν) (Φ : FinslerStructure (𝔼 n) M)
    (Ψ : FinslerStructure (𝔼 n) N) {f : M → N} (hf : MDifferentiable (𝓡 n) (𝓡 n) f)
    (hemb : MeasurableEmbedding f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x))
    (h : ∀ x v, Ψ.norm (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ Φ.norm x v) {s : Set M}
    (hs : MeasurableSet s) : Ψ.volume ν (f '' s) ≤ Φ.volume ν s := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (𝔼 n) M
  rw [← hemb.comap_apply, ← one_mul (Φ.volume ν s)]
  refine MetricVolume.measure_le_mul_of_locally_le
    (fun p ↦ ⟨_, chart_source_mem_nhds (𝔼 n) p, fun t ht htm ↦ ?_⟩) hs
  obtain ⟨h1, h2, h3⟩ := volume_eq_lintegral_chartAt hν Φ Ψ hf hemb.injective hd p htm ht
  rw [hemb.comap_apply, one_mul, h1, h2]
  refine setLIntegral_mono' (measurableSet_chartAt_image p htm ht) fun z hz ↦ ?_
  obtain ⟨-, h5, h6⟩ := h3 z hz
  refine ENNReal.ofReal_le_ofReal (hν.mono h5 fun v ↦ ?_)
  obtain ⟨w, h7, h8⟩ := h6 v
  rw [h7, h8]
  exact h _ w

/-- A map whose differentials do not decrease norms does not decrease volumes. -/
theorem le_volume_image (hν : IsNormVolume ν) (Φ : FinslerStructure (𝔼 n) M)
    (Ψ : FinslerStructure (𝔼 n) N) {f : M → N} (hf : MDifferentiable (𝓡 n) (𝓡 n) f)
    (hemb : MeasurableEmbedding f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x))
    (h : ∀ x v, Φ.norm x v ≤ Ψ.norm (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)) {s : Set M}
    (hs : MeasurableSet s) : Φ.volume ν s ≤ Ψ.volume ν (f '' s) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (𝔼 n) M
  rw [← hemb.comap_apply, ← one_mul (((Ψ.volume ν).comap f) s)]
  refine MetricVolume.measure_le_mul_of_locally_le
    (fun p ↦ ⟨_, chart_source_mem_nhds (𝔼 n) p, fun t ht htm ↦ ?_⟩) hs
  obtain ⟨h1, h2, h3⟩ := volume_eq_lintegral_chartAt hν Φ Ψ hf hemb.injective hd p htm ht
  rw [hemb.comap_apply, one_mul, h1, h2]
  refine setLIntegral_mono' (measurableSet_chartAt_image p htm ht) fun z hz ↦ ?_
  obtain ⟨h4, -, h6⟩ := h3 z hz
  refine ENNReal.ofReal_le_ofReal (hν.mono h4 fun v ↦ ?_)
  obtain ⟨w, h7, h8⟩ := h6 v
  rw [h7, h8]
  exact h _ w

end Maps

end FinslerStructure

end TopComb.FinslerVolume
