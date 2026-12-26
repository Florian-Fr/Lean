module

public import TopComb.FinslerVolume.EllipsoidVolumes
public import TopComb.FinslerVolume.LoewnerNorm
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TopComb.MetricVolume.HausdorffVolume

/-!
# Extremal Riemannian volumes for a Finsler structure

A continuous Riemannian metric is a Finsler structure whose norms are Euclidean
(`FinslerStructure.IsRiemannian`). On such structures all volumes of norms define the same measure,
the Riemannian volume (`FinslerStructure.volume_ofRiemannian`).

## Main results

* `FinslerStructure.isLeast_volume_isRiemannian`: the measure of a Finsler structure `Φ` for the
  inscribed Euclidean volume is the smallest Riemannian volume of the continuous Riemannian metrics
  that are greater than or equal to `Φ`. The minimum is attained at the metric `Φ.john`, whose unit
  balls are the ellipsoids of largest volume in the unit balls of `Φ`.
* `FinslerStructure.isGreatest_volume_isRiemannian`: the measure for the circumscribed Euclidean
  volume is the largest Riemannian volume of the continuous Riemannian metrics that are less than or
  equal to `Φ`. The maximum is attained at `Φ.loewner`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 5.5.15
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Filter Module TauCeti
open scoped ENNReal NNReal Manifold Topology ContDiff

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace FinslerStructure

variable {n : ℕ} {ν ν' : Seminorm ℝ (𝔼 n) → ℝ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M]

/-! ### Structures with Euclidean norms -/

/-- The norms of the Finsler structure are Euclidean: the structure is a continuous Riemannian
metric. -/
def IsRiemannian (Φ : FinslerStructure (𝔼 n) M) : Prop :=
  ∀ x, ∃ B : TangentSpace (𝓡 n) x →ₗ[ℝ] 𝔼 n, ∀ v, Φ.norm x v = ‖B v‖

/-- The norm of a Finsler structure at `x` in linear coordinates `L` of the tangent space. -/
noncomputable def normComp (Φ : FinslerStructure (𝔼 n) M) (x : M)
    (L : 𝔼 n →ₗ[ℝ] TangentSpace (𝓡 n) x) : Seminorm ℝ (𝔼 n) := (Φ.norm x).comp L

section Measure

variable [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

/-- An inequality between the volumes of the norms at all points implies the inequality between
the measures. -/
theorem volume_le_volume (hν : IsNormVolume ν) (hν' : IsNormVolume ν')
    {Φ Ψ : FinslerStructure (𝔼 n) M}
    (h : ∀ x (L : 𝔼 n →ₗ[ℝ] TangentSpace (𝓡 n) x), Function.Injective L →
      ν (Φ.normComp x L) ≤ ν' (Ψ.normComp x L)) : Φ.volume ν ≤ Ψ.volume ν' := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (𝔼 n) M
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [← one_mul (Ψ.volume ν' s)]
  refine MetricVolume.measure_le_mul_of_locally_le
    (fun p ↦ ⟨_, chart_source_mem_nhds (𝔼 n) p, fun t ht htm ↦ ?_⟩) hs
  set ψ := chartAt (𝔼 n) p
  have ht' : MeasurableSet (ψ '' t) := measurableSet_chartAt_image p htm ht
  have htt : ψ '' t ⊆ ψ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact ψ.map_source (ht hx)
  have himage : ψ.symm '' (ψ '' t) = t := ψ.symm_image_image_of_subset_source ht
  have hinj : InjOn ψ.symm (ψ '' t) := ψ.symm.injOn.mono htt
  have hφ : ∀ z ∈ ψ '' t, MDifferentiableAt (𝓡 n) (𝓡 n) ψ.symm z := fun z hz ↦
    mdifferentiableAt_atlas_symm (chart_mem_atlas (𝔼 n) p) (htt hz)
  have hd : ∀ z ∈ ψ '' t, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ.symm z) := fun z hz ↦
    injective_mfderiv_chartAt_symm p (htt hz)
  have h1 := Φ.volume_image hν ht' hinj hφ hd
  have h2 := Ψ.volume_image hν' ht' hinj hφ hd
  rw [himage] at h1 h2
  rw [one_mul, h1, h2]
  exact setLIntegral_mono' ht' fun z hz ↦ ENNReal.ofReal_le_ofReal
    (h (ψ.symm z) (mfderiv (𝓡 n) (𝓡 n) ψ.symm z).toLinearMap (hd z hz))

/-- On Riemannian metrics all volumes of norms define the same measure. -/
theorem IsRiemannian.volume_eq {Φ : FinslerStructure (𝔼 n) M} (hΦ : Φ.IsRiemannian)
    (hν : IsNormVolume ν) (hν' : IsNormVolume ν') : Φ.volume ν = Φ.volume ν' := by
  have key (x : M) (L : 𝔼 n →ₗ[ℝ] TangentSpace (𝓡 n) x) (hL : Function.Injective L) :
      ν (Φ.normComp x L) = ν' (Φ.normComp x L) := by
    obtain ⟨B, hB⟩ := hΦ x
    have hdef : IsDefinite (Φ.normComp x L) := (Φ.definite x).comp hL
    have h1 : Φ.normComp x L = (normSeminorm ℝ (𝔼 n)).comp (B ∘ₗ L) :=
      Seminorm.ext fun v ↦ hB (L v)
    have hd : LinearMap.det (B ∘ₗ L) ≠ 0 :=
      det_ne_zero_of_le_norm hdef fun v ↦ (hB (L v)).le
    have hE := IsDefinite.normSeminorm (𝔼 n)
    rw [h1, hν.comp hE hd, hν'.comp hE hd, hν.euclidean, hν'.euclidean]
  exact (volume_le_volume hν hν' fun x L hL ↦ (key x L hL).le).antisymm
    (volume_le_volume hν' hν fun x L hL ↦ (key x L hL).ge)

end Measure

/-! ### The metrics of the extremal ellipsoids -/

/-- A continuous operation `J` on norms on `ℝⁿ` that is natural with respect to linear automorphisms
gives an operation on Finsler structures. -/
noncomputable def map (Φ : FinslerStructure (𝔼 n) M) (J : Seminorm ℝ (𝔼 n) → Seminorm ℝ (𝔼 n))
    (hdef : ∀ {p : Seminorm ℝ (𝔼 n)}, IsDefinite p → IsDefinite (J p))
    (hcomp : ∀ {p : Seminorm ℝ (𝔼 n)}, IsDefinite p → ∀ {A : 𝔼 n →ₗ[ℝ] 𝔼 n}, LinearMap.det A ≠ 0 →
      J (p.comp A) = (J p).comp A)
    (hcont : ∀ {P : 𝔼 n → Seminorm ℝ (𝔼 n)} {Ω : Set (𝔼 n)}, IsOpen Ω →
      (∀ x ∈ Ω, IsDefinite (P x)) →
      ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ P z.1 z.2) (Ω ×ˢ univ) →
      ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ J (P z.1) z.2) (Ω ×ˢ univ)) :
    FinslerStructure (𝔼 n) M where
  norm x := J (Φ.norm x)
  definite x := hdef (Φ.definite x)
  continuous := by
    refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
    set ψ := chartAt (𝔼 n) z₀.proj
    have hz₀ : z₀.proj ∈ ψ.source := mem_chart_source (𝔼 n) z₀.proj
    -- In the chart the norm at `x` is the composition of a continuous family with `dψₓ`.
    let P : 𝔼 n → Seminorm ℝ (𝔼 n) := fun y ↦ Φ.read ψ.symm y
    have hP : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ J (P z.1) z.2) (ψ.target ×ˢ univ) :=
      hcont ψ.open_target
        (fun y hy ↦ Φ.isDefinite_read (injective_mfderiv_chartAt_symm z₀.proj hy))
        (Φ.isFinsler_read_chartAt_symm z₀.proj).continuousOn
    let T : TangentBundle (𝓡 n) M → 𝔼 n × 𝔼 n := fun z ↦
      (ψ z.proj, (mfderiv (𝓡 n) (𝓡 n) ψ z.proj z.snd : 𝔼 n))
    have hopen : IsOpen (TotalSpace.proj ⁻¹' ψ.source : Set (TangentBundle (𝓡 n) M)) :=
      ψ.open_source.preimage (FiberBundle.continuous_proj (𝔼 n) (TangentSpace (𝓡 n)))
    have hT : ContinuousOn T (TotalSpace.proj ⁻¹' ψ.source) := by
      have h1 := (contMDiffOn_chart (I := 𝓡 n) (n := 1)
        (x := z₀.proj)).continuousOn_tangentMapWithin le_rfl ψ.open_source.uniqueMDiffOn
      refine ((tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous.comp_continuousOn h1).congr
        fun z hz ↦ ?_
      change _ = (ψ z.proj, (mfderivWithin (𝓡 n) (𝓡 n) ψ ψ.source z.proj z.snd : 𝔼 n))
      rw [mfderivWithin_of_isOpen ψ.open_source hz]
      rfl
    have hJ : ContinuousOn (fun z ↦ J (P (T z).1) (T z).2)
        (TotalSpace.proj ⁻¹' ψ.source) :=
      hP.comp hT fun z hz ↦ ⟨ψ.map_source hz, mem_univ _⟩
    refine (hJ.continuousAt (hopen.mem_nhds hz₀)).congr ?_
    filter_upwards [hopen.mem_nhds hz₀] with z hz
    let D : 𝔼 n →ₗ[ℝ] 𝔼 n := (mfderiv (𝓡 n) (𝓡 n) ψ z.proj).toLinearMap
    have hread : (P (ψ z.proj)).comp D = Φ.norm z.proj :=
      Seminorm.ext fun v ↦ Φ.read_chartAt_symm_mfderiv hz v
    have hdefP : IsDefinite (P (ψ z.proj)) :=
      Φ.isDefinite_read (injective_mfderiv_chartAt_symm z₀.proj (ψ.map_source hz))
    have hD : LinearMap.det D ≠ 0 := by
      have hinj : Function.Injective D :=
        LinearMap.ker_eq_bot.1 ((mdifferentiable_chart z₀.proj).ker_mfderiv_eq_bot hz)
      exact ((LinearMap.isUnit_iff_isUnit_det D).1 ((LinearMap.isUnit_iff_ker_eq_bot D).2
        (LinearMap.ker_eq_bot.2 hinj))).ne_zero
    have h2 := hcomp hdefP hD
    rw [hread] at h2
    exact (DFunLike.congr_fun h2 z.snd).symm

/-- The Riemannian metric whose unit balls are the ellipsoids of largest volume in the unit balls of
the Finsler structure `Φ`. -/
noncomputable def john (Φ : FinslerStructure (𝔼 n) M) : FinslerStructure (𝔼 n) M :=
  Φ.map johnNorm isDefinite_johnNorm (fun hp _ hA ↦ johnNorm_comp hp hA) continuousOn_johnNorm

/-- The Riemannian metric whose unit balls are the ellipsoids of smallest volume that contain the
unit balls of the Finsler structure `Φ`. -/
noncomputable def loewner (Φ : FinslerStructure (𝔼 n) M) : FinslerStructure (𝔼 n) M :=
  Φ.map loewnerNorm isDefinite_loewnerNorm (fun hp _ hA ↦ loewnerNorm_comp hp hA)
    continuousOn_loewnerNorm

theorem isRiemannian_john (Φ : FinslerStructure (𝔼 n) M) : Φ.john.IsRiemannian := fun x ↦ by
  obtain ⟨B, hB, -⟩ := exists_johnNorm_eq (n := n) (Φ.definite x)
  exact ⟨B, hB⟩

theorem norm_le_norm_john (Φ : FinslerStructure (𝔼 n) M) (x : M) (v : TangentSpace (𝓡 n) x) :
    Φ.norm x v ≤ Φ.john.norm x v := le_johnNorm (n := n) (Φ.definite x) v

theorem isRiemannian_loewner (Φ : FinslerStructure (𝔼 n) M) : Φ.loewner.IsRiemannian := fun x ↦ by
  obtain ⟨B, hB, -⟩ := exists_loewnerNorm_eq (n := n) (Φ.definite x)
  exact ⟨B, hB⟩

theorem norm_loewner_le_norm (Φ : FinslerStructure (𝔼 n) M) (x : M) (v : TangentSpace (𝓡 n) x) :
    Φ.loewner.norm x v ≤ Φ.norm x v := loewnerNorm_le (n := n) (Φ.definite x) v

section Measure

variable [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The inscribed volume is the smallest Riemannian volume.** Among the volumes of the continuous
Riemannian metrics that are greater than or equal to the Finsler structure `Φ`, the measure of `Φ`
for the inscribed Euclidean volume is the smallest one. The Riemannian volume is written as the
measure of an arbitrary volume of norms `ν`. -/
theorem isLeast_volume_isRiemannian (hν : IsNormVolume ν) (Φ : FinslerStructure (𝔼 n) M) :
    IsLeast {μ | ∃ Ψ : FinslerStructure (𝔼 n) M, Ψ.IsRiemannian ∧
      (∀ x v, Φ.norm x v ≤ Ψ.norm x v) ∧ μ = Ψ.volume ν} (Φ.volume inscribedVolume) := by
  have hI := isNormVolume_inscribedVolume (n := n)
  constructor
  · refine ⟨Φ.john, Φ.isRiemannian_john, Φ.norm_le_norm_john, ?_⟩
    have key (x : M) (L : 𝔼 n →ₗ[ℝ] TangentSpace (𝓡 n) x) (hL : Function.Injective L) :
        ν (Φ.john.normComp x L) = inscribedVolume (Φ.normComp x L) := by
      let L' : 𝔼 n →ₗ[ℝ] 𝔼 n := L
      have hd : LinearMap.det L' ≠ 0 :=
        ((LinearMap.isUnit_iff_isUnit_det L').1 ((LinearMap.isUnit_iff_ker_eq_bot L').2
          (LinearMap.ker_eq_bot.2 hL))).ne_zero
      have h1 : johnNorm (Φ.normComp x L) = Φ.john.normComp x L :=
        johnNorm_comp (n := n) (Φ.definite x) hd
      rw [← h1]
      exact hν.apply_johnNorm ((Φ.definite x).comp hL)
    exact (volume_le_volume hI hν fun x L hL ↦ (key x L hL).ge).antisymm
      (volume_le_volume hν hI fun x L hL ↦ (key x L hL).le)
  · rintro _ ⟨Ψ, hΨ, hle, rfl⟩
    rw [hΨ.volume_eq hν hI]
    exact volume_le_volume hI hI fun x L hL ↦
      hI.mono ((Φ.definite x).comp hL) fun v ↦ hle x (L v)

/-- **The circumscribed volume is the largest Riemannian volume.** Among the volumes of the
continuous Riemannian metrics that are less than or equal to the Finsler structure `Φ`, the measure
of `Φ` for the circumscribed Euclidean volume is the largest one. -/
theorem isGreatest_volume_isRiemannian (hν : IsNormVolume ν) (Φ : FinslerStructure (𝔼 n) M) :
    IsGreatest {μ | ∃ Ψ : FinslerStructure (𝔼 n) M, Ψ.IsRiemannian ∧
      (∀ x v, Ψ.norm x v ≤ Φ.norm x v) ∧ μ = Ψ.volume ν} (Φ.volume circumscribedVolume) := by
  have hC := isNormVolume_circumscribedVolume (n := n)
  constructor
  · refine ⟨Φ.loewner, Φ.isRiemannian_loewner, Φ.norm_loewner_le_norm, ?_⟩
    have key (x : M) (L : 𝔼 n →ₗ[ℝ] TangentSpace (𝓡 n) x) (hL : Function.Injective L) :
        ν (Φ.loewner.normComp x L) = circumscribedVolume (Φ.normComp x L) := by
      let L' : 𝔼 n →ₗ[ℝ] 𝔼 n := L
      have hd : LinearMap.det L' ≠ 0 :=
        ((LinearMap.isUnit_iff_isUnit_det L').1 ((LinearMap.isUnit_iff_ker_eq_bot L').2
          (LinearMap.ker_eq_bot.2 hL))).ne_zero
      have h1 : loewnerNorm (Φ.normComp x L) = Φ.loewner.normComp x L :=
        loewnerNorm_comp (n := n) (Φ.definite x) hd
      rw [← h1]
      exact hν.apply_loewnerNorm ((Φ.definite x).comp hL)
    exact (volume_le_volume hC hν fun x L hL ↦ (key x L hL).ge).antisymm
      (volume_le_volume hν hC fun x L hL ↦ (key x L hL).le)
  · rintro _ ⟨Ψ, hΨ, hle, rfl⟩
    rw [hΨ.volume_eq hν hC]
    exact volume_le_volume hC hC fun x L hL ↦
      hC.mono ((Ψ.definite x).comp hL) fun v ↦ hle x (L v)

end Measure

/-! ### Riemannian volume -/

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (𝔼 n) (fun x : M ↦ TangentSpace (𝓡 n) x)]

variable (n M) in
/-- The Finsler structure of a continuous Riemannian metric. -/
noncomputable def ofRiemannian : FinslerStructure (𝔼 n) M where
  norm x := normSeminorm ℝ (TangentSpace (𝓡 n) x)
  definite x v hv := norm_eq_zero.1 hv
  continuous := by
    have h : Continuous fun z : TangentBundle (𝓡 n) M ↦
        (⟨z.proj, z.snd⟩ : TotalSpace (𝔼 n) fun x : M ↦ TangentSpace (𝓡 n) x) := continuous_id
    refine (Real.continuous_sqrt.comp (h.inner_bundle h)).congr fun z ↦ ?_
    exact (norm_eq_sqrt_real_inner z.snd).symm

theorem isRiemannian_ofRiemannian : (ofRiemannian n M).IsRiemannian := fun x ↦ by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) := inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
  have h : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin (𝕜 := ℝ)
  let O := ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (finCongr h)).repr
  exact ⟨(O : TangentSpace (𝓡 n) x ≃ₗ[ℝ] 𝔼 n).toLinearMap, fun v ↦ (O.norm_map v).symm⟩

/-- **Volumes on Riemannian manifolds.** On a manifold with a continuous Riemannian metric the
measure of every volume of norms is the Riemannian volume. -/
theorem volume_ofRiemannian [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    (hν : IsNormVolume ν) : (ofRiemannian n M).volume ν = riemannianVolume (𝓡 n) M := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (𝔼 n) M
  have key (p : M) (t : Set M) (ht : t ⊆ (chartAt (𝔼 n) p).source) (htm : MeasurableSet t) :
      (ofRiemannian n M).volume ν t = riemannianVolume (𝓡 n) M t := by
    set ψ := chartAt (𝔼 n) p
    have ht' : MeasurableSet (ψ '' t) := measurableSet_chartAt_image p htm ht
    have htt : ψ '' t ⊆ ψ.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact ψ.map_source (ht hx)
    have himage : ψ.symm '' (ψ '' t) = t := ψ.symm_image_image_of_subset_source ht
    have hinj : InjOn ψ.symm (ψ '' t) := ψ.symm.injOn.mono htt
    have hφ : ∀ z ∈ ψ '' t, MDifferentiableAt (𝓡 n) (𝓡 n) ψ.symm z := fun z hz ↦
      mdifferentiableAt_atlas_symm (chart_mem_atlas (𝔼 n) p) (htt hz)
    have hd : ∀ z ∈ ψ '' t, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ.symm z) := fun z hz ↦
      injective_mfderiv_chartAt_symm p (htt hz)
    have h1 := (ofRiemannian n M).volume_image hν ht' hinj hφ hd
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have h2 := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 n) rfl ht' hinj hφ
      fun _ ↦ 1
    rw [himage] at h1 h2
    rw [setLIntegral_one, b.addHaar_eq_volume] at h2
    rw [h1, h2]
    refine setLIntegral_congr_fun ht' fun z hz ↦ ?_
    have : FiniteDimensional ℝ (TangentSpace (𝓡 n) (ψ.symm z)) :=
      inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
    have h : finrank ℝ (TangentSpace (𝓡 n) (ψ.symm z)) = n := finrank_euclideanSpace_fin (𝕜 := ℝ)
    let O := ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (ψ.symm z))).reindex
      (finCongr h)).repr.symm
    have h3 := hν.comp_eq_normDet_mul ((ofRiemannian n M).definite (ψ.symm z)) O
      (f := (mfderiv (𝓡 n) (𝓡 n) ψ.symm z).toLinearMap) (hd z hz)
    have h4 : ((ofRiemannian n M).norm (ψ.symm z)).comp
        (O : 𝔼 n ≃ₗ[ℝ] TangentSpace (𝓡 n) (ψ.symm z)).toLinearMap = normSeminorm ℝ (𝔼 n) :=
      Seminorm.ext fun v ↦ O.norm_map v
    rw [h4, hν.euclidean, mul_one] at h3
    change _ = ENNReal.ofReal (riemannianJacobian b.toBasis ψ.symm z) * 1
    rw [mul_one, riemannianJacobian_eq_normDet]
    exact congrArg ENNReal.ofReal h3
  refine le_antisymm (Measure.le_iff.2 fun s hs ↦ ?_) (Measure.le_iff.2 fun s hs ↦ ?_)
  · rw [← one_mul (riemannianVolume (𝓡 n) M s)]
    exact MetricVolume.measure_le_mul_of_locally_le (fun p ↦ ⟨_, chart_source_mem_nhds (𝔼 n) p,
      fun t ht htm ↦ by rw [one_mul, key p t ht htm]⟩) hs
  · rw [← one_mul ((ofRiemannian n M).volume ν s)]
    exact MetricVolume.measure_le_mul_of_locally_le (fun p ↦ ⟨_, chart_source_mem_nhds (𝔼 n) p,
      fun t ht htm ↦ by rw [one_mul, key p t ht htm]⟩) hs

end Riemannian

end FinslerStructure

end TopComb.FinslerVolume
