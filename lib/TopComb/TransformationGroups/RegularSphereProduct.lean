module

public import TopComb.TransformationGroups.NormSqProduct
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Regular levels on linear subspheres

For the fixed-set version of Kushkuley and Balanov, Lemma 3.6 and Remark 3.3,
the operators defining the squared-norm product need not preserve the fixed
subspace. The direction of increase in Lemma 3.7 lies in the span of the
current point and the nearby zero, so it is still available on any subsphere
containing both points.
-/

@[expose] public section

open Metric Module Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace TopComb

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (T : ι → E →L[ℝ] E) (s : Finset ι) (j : F →ₗᵢ[ℝ] E)

/-- The derivative estimate for a product of squared norms pulls back along
a linear isometry, with the same tangent direction on its domain. -/
theorem eventually_fderiv_normSqProduct_comp_pos {z : F} (hz : ‖z‖ = 1)
    (hzero : normSqProduct T s (j z) = 0) :
    ∀ᶠ x in 𝓝 z, 0 < normSqProduct T s (j x) →
      0 < fderiv ℝ (normSqProduct T s ∘ j) x (⟪x, z⟫ • x - z) := by
  have h := eventually_fderiv_normSqProduct_pos T s ((j.norm_map z).trans hz) hzero
  filter_upwards [(j.continuous.tendsto z).eventually h] with x hx hpos
  have hd := (contDiff_normSqProduct T s).differentiable (by simp) (j x)
  rw [fderiv_comp x hd (j.contDiff (n := 1) |>.differentiable one_ne_zero x),
    ContinuousLinearMap.comp_apply]
  have he : fderiv ℝ j x = j.toContinuousLinearMap :=
    j.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [he]
  change 0 < fderiv ℝ (normSqProduct T s) (j x) (j _)
  rw [map_sub, map_smul, ← j.inner_map_map x z]
  exact hx hpos

variable {n : ℕ} [Fact (finrank ℝ F = n + 1)]

/-- Lift a direction tangent to the unit sphere to a vector on which the
manifold derivative of the restricted function is positive. -/
theorem exists_mvfderiv_sphere_pos {f : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : sphere (0 : F) 1) {v : F} (hv : ⟪(x : F), v⟫ = 0) (hp : 0 < fderiv ℝ f x v) :
    ∃ w, 0 < mvfderiv (𝓡 n) (f ∘ Subtype.val) x w := by
  have hm : v ∈ (mvfderiv (𝓡 n) ((↑) : sphere (0 : F) 1 → F) x).range := by
    rwa [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right]
  obtain ⟨w, hw⟩ := hm
  refine ⟨w, ?_⟩
  rw [mvfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (m := 1) (n := n) x).mdifferentiableAt one_ne_zero),
    mvfderiv_eq_fderiv]
  rw [← hw] at hp
  exact hp

/-- All sufficiently small positive levels of the restriction to a unit
subsphere are regular. Compactness is needed only on the subsphere. -/
theorem exists_regular_levels_normSqProduct_comp :
    let f : sphere (0 : F) 1 → ℝ := fun x => normSqProduct T s (j x)
    ∃ c : ℝ, 0 < c ∧ ∀ x, 0 < f x → f x ≤ c → mfderiv (𝓡 n) 𝓘(ℝ) f x ≠ 0 := by
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
  let f : sphere (0 : F) 1 → ℝ := fun x => normSqProduct T s (j x)
  have hf : ContDiff ℝ ∞ (normSqProduct T s ∘ j) := (contDiff_normSqProduct T s).comp j.contDiff
  have hc : Continuous f := hf.continuous.comp continuous_subtype_val
  let P (x) := 0 < f x → mfderiv (𝓡 n) 𝓘(ℝ) f x ≠ 0
  have h : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ x ∈ f ⁻¹' {y}, P x := by
    refine hc.isClosedMap.eventually_nhds_fiber _ fun z hz => ?_
    have hpos := eventually_fderiv_normSqProduct_comp_pos T s j (norm_eq_of_mem_sphere z) hz
    filter_upwards [(continuous_subtype_val.tendsto z).eventually hpos] with x hx hfx hcrit
    have ht : ⟪(x : F), ⟪(x : F), z.val⟫ • x.val - z.val⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow, mul_one, sub_self]
    obtain ⟨w, hw⟩ := exists_mvfderiv_sphere_pos (n := n) hf x ht (hx hfx)
    change 0 < mvfderiv (𝓡 n) f x w at hw
    simp [mvfderiv, hcrit] at hw
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r / 2, half_pos hr, fun x hx hle => hh (y := f x) ?_ x rfl hx⟩
  rw [dist_zero_right, Real.norm_of_nonneg hx.le]
  exact hle.trans_lt (half_lt_self hr)

/-- On a manifold without boundary every point of a regular level belongs to
the frontier of the strict sublevel. Otherwise it would be a local minimum. -/
theorem frontier_lt_eq_of_mfderiv_ne_zero {D X : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [TopologicalSpace X] [ChartedSpace D X] {f : X → ℝ}
    (hf : Continuous f) (c : ℝ) (hr : ∀ x, f x = c → mfderiv 𝓘(ℝ, D) 𝓘(ℝ) f x ≠ 0) :
    frontier {x | f x < c} = {x | f x = c} := by
  refine Set.Subset.antisymm (frontier_lt_subset_eq hf continuous_const) fun x hx => ?_
  change f x = c at hx
  rw [(isOpen_lt hf (continuous_const (y := c))).frontier_eq]
  refine ⟨?_, fun h => hx.not_lt h⟩
  by_contra hn
  have hm : IsLocalMin f x := by
    rw [mem_closure_iff_frequently] at hn
    filter_upwards [Filter.not_frequently.mp hn] with y hy
    exact hx.le.trans (not_lt.mp hy)
  have hmin : IsLocalMin (f ∘ (extChartAt 𝓘(ℝ, D) x).symm) (extChartAt 𝓘(ℝ, D) x x) :=
    IsLocalMin.comp_continuous (by rw [extChartAt_to_inv]; exact hm)
      (continuousAt_extChartAt_symm x)
  apply hr x hx
  have hd := IsLocalMin.fderiv_eq_zero hmin
  simp [mfderiv, writtenInExtChartAt] at hd ⊢
  simp [hd]

/-- A strict sublevel with regular bounding value has a smooth embedded
frontier with a model of codimension one. -/
theorem exists_smoothEmbedding_frontier_lt {D X : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] [TopologicalSpace X] [ChartedSpace D X]
    [IsManifold 𝓘(ℝ, D) ∞ X] {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ) ∞ f)
    (c : ℝ) (hr : ∀ x, f x = c → mfderiv 𝓘(ℝ, D) 𝓘(ℝ) f x ≠ 0)
    {d : ℕ} (hd : finrank ℝ D - 1 = d) :
    let A := frontier {x | f x < c}
    ∃ _ : ChartedSpace (Fin d → ℝ) A, IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ A ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, D) ∞ ((↑) : A → X) := by
  have hv : TauCeti.IsRegularValue 𝓘(ℝ, D) 𝓘(ℝ) f c :=
    TauCeti.isRegularValue_iff.mpr fun x hx => TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.mpr
      (fun h => hr x hx (TauCeti.mvfderiv_eq_zero_iff.mp h))
  have hn : finrank ℝ D - finrank ℝ ℝ = d := by rw [finrank_self]; exact hd
  have h1 : 1 ≤ (∞ : ℕ∞ω) := by simp
  rw [frontier_lt_eq_of_mfderiv_ne_zero hf.continuous c hr]
  exact ⟨TauCeti.regularLevelChartedSpace (fun x _ => (hf x).of_le h1) hv hn,
    TauCeti.isManifold_regularLevel h1 (fun x _ => hf x) hv hn,
    TauCeti.isSmoothEmbedding_coe_regularLevel h1 (fun x _ => hf x) hv hn⟩

end TopComb
