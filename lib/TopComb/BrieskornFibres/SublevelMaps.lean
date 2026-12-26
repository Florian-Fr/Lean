module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel

@[expose] public section

/-!
# Smooth maps into regular sublevels

Let `f : M → ℝ` be a smooth function on a manifold without boundary and let `c` be a regular value.
A map into the sublevel `{x | f x ≤ c}` is smooth if and only if it is smooth as a map into `M`
(`TopComb.BrieskornFibres.contMDiff_sublevel_iff`): the charts of the sublevel are restrictions of
smooth maps on open sets of `M`.
-/

open Set Function Module Filter Topology TauCeti

open scoped ContDiff Manifold

namespace TopComb.BrieskornFibres

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {c : ℝ}
  (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f c) (hn : finrank ℝ E = n + 1)

include hf hreg hn in
/-- **Maps into a sublevel** at a regular value are smooth if they are smooth as maps into the
ambient manifold. -/
theorem contMDiff_sublevel_of_val {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {g : N → {x | f x ≤ c}} (hg : ContMDiff J I ∞ fun y => (g y).1) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    ContMDiff J (𝓡∂ (n + 1)) ∞ g := by
  have hf₁ : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le (by simp)
  let _ := scalarRegularSublevelChartedSpace hf₁ hreg hn
  have hgc : Continuous g := hg.continuous.subtype_mk _
  intro y
  rw [contMDiffAt_iff_target]
  refine ⟨hgc.continuousAt, ?_⟩
  have hsrc : ∀ᶠ z in 𝓝 y, g z ∈ (scalarRegularSublevelChartAt hf₁ hreg hn (g y)).source :=
    hgc.continuousAt.eventually_mem
      ((scalarRegularSublevelChartAt hf₁ hreg hn (g y)).open_source.mem_nhds
        (mem_scalarRegularSublevelChartAt_source hf₁ hreg hn _))
  have he : ∀ z, extChartAt (𝓡∂ (n + 1)) (g y) z =
      (scalarRegularSublevelChartAt hf₁ hreg hn (g y) z).1 := fun z => by
    rw [extChartAt_coe, scalarRegularSublevelChartedSpace_chartAt]
    rfl
  have hyc : f (g y) ≤ c := (g y).2
  rcases hyc.lt_or_eq with hy | hy
  · obtain ⟨r, -, -, hr⟩ := exists_scalarRegularSublevelChartAt_of_lt hf₁ hreg hn hy
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun z => ContinuousLinearEquiv.ofFinrankEq
      (𝕜 := ℝ) (E := E) (F := EuclideanSpace ℝ (Fin (n + 1)))
      (by rw [hn, finrank_euclideanSpace_fin])
        (extChartAt I (g y : M) (g z) - extChartAt I (g y : M) (g y)) +
          EuclideanSpace.single 0 (2 * r)) ?_ ?_
    · have h₁ : ContMDiffAt J 𝓘(ℝ, E) ∞ (fun z => extChartAt I (g y : M) (g z)) y :=
        ContMDiffAt.comp y (contMDiffAt_extChartAt (n := ∞)) hg.contMDiffAt
      have h₂ : ContDiff ℝ ∞ fun v : E => ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
          (F := EuclideanSpace ℝ (Fin (n + 1))) (by rw [hn, finrank_euclideanSpace_fin])
            (v - extChartAt I (g y : M) (g y)) + EuclideanSpace.single 0 (2 * r) :=
        ((ContinuousLinearEquiv.contDiff _).comp (contDiff_id.sub contDiff_const)).add
          contDiff_const
      exact h₂.contMDiff.contMDiffAt.comp y h₁
    · filter_upwards [hsrc] with z hz
      exact (he _).trans (hr _ hz).2
  · let φ := scalarSubmersionChartAt (hf₁.contMDiffAt) (hreg.isRegularPoint hy)
    have hφ : φ ∈ IsManifold.maximalAtlas I ∞ M :=
      scalarSubmersionChartAt_mem_maximalAtlas _ _ fun _ _ => hf.contMDiffAt
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun z =>
      scalarRegularSublevelFaceEquiv hn (hreg.isRegularPoint hy) (φ.extend I (g z))) ?_ ?_
    · have h₁ : ContMDiffAt J 𝓘(ℝ, E) ∞ (fun z => φ.extend I (g z)) y :=
        ContMDiffAt.comp y (φ.contMDiffAt_extend hφ (mem_scalarSubmersionChartAt_source _ _))
          hg.contMDiffAt
      exact (ContinuousLinearEquiv.contDiff _).contMDiff.contMDiffAt.comp y h₁
    · filter_upwards [hsrc] with z hz
      exact (he _).trans (scalarRegularSublevelChartAt_apply_of_eq hf₁ hreg hn hy hz)

include hf hreg hn in
/-- **Maps into a sublevel** at a regular value are smooth if and only if they are smooth as maps
into the ambient manifold. -/
theorem contMDiff_sublevel_iff {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {g : N → {x | f x ≤ c}} :
    letI := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
    ContMDiff J (𝓡∂ (n + 1)) ∞ g ↔ ContMDiff J I ∞ fun y => (g y).1 := by
  let _ := scalarRegularSublevelChartedSpace (hf.of_le (m := 1) (by simp)) hreg hn
  exact ⟨fun h => (contMDiff_subtypeVal_scalarRegularSublevel hreg hn (by simp) hf).comp h,
    contMDiff_sublevel_of_val hf hreg hn⟩

end TopComb.BrieskornFibres
