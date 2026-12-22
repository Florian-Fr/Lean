module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential

/-! # First derivatives along moving evaluation points

In the weak Whitney topology, the derivative of a smooth map precomposed with a fixed
smooth parametrization varies continuously with the map and the parameter.
-/

@[expose] public section

open Filter
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace TopComb.Multijet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint continuity of the first derivative of evaluation along a parametrization.
The parametrization only needs to be smooth at the given point, so it can include
the inverse of a chart. -/
theorem continuousAt_fderiv_eval_comp (a : L → X) (x : L) (ha : ContMDiffAt 𝓘(ℝ, L) I ∞ a x)
    (f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯) :
    ContinuousAt (fun p : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ × L =>
      fderiv ℝ (fun t => p.1 (a t)) p.2) (f, x) := by
  let c := extChartAt I (a x)
  let b := c ∘ a
  have hb : ContDiffAt ℝ 1 b x :=
    (contMDiffAt_extChartAt.comp x ha).contDiffAt.of_le (by simp)
  have hD : ContinuousAt (fun q : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ × E =>
      fderivWithin ℝ (q.1 ∘ c.symm) c.target q.2) (f, b x) := by
    have ht : c.target ∈ 𝓝 (b x) := extChartAt_target_mem_nhds (a x)
    rw [ContinuousAt, nhds_prod_eq, ← nhdsWithin_eq_nhds.mpr ht]
    exact TauCeti.tendsto_fderivWithin_extChartAt (f₀ := f) (y := (0 : V)) (by simp)
      (mem_extChartAt_target (a x)) (by simp)
  have hp : ContinuousAt (fun p : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ × L => (p.1, b p.2)) (f, x) :=
    continuousAt_fst.prodMk (hb.continuousAt.comp_of_eq continuousAt_snd rfl)
  apply ((hD.comp_of_eq hp rfl).clm_comp ((hb.continuousAt_fderiv one_ne_zero).comp_of_eq
    continuousAt_snd rfl)).congr
  have hs : ∀ᶠ t in 𝓝 x, a t ∈ c.source :=
    ha.continuousAt.eventually ((isOpen_extChartAt_source (a x)).eventually_mem
      (mem_extChartAt_source (a x)))
  filter_upwards [continuousAt_snd.eventually (hb.eventually (by simp)),
    continuousAt_snd.eventually (eventually_eventually_nhds.mpr hs)] with p hb' hs'
  have ht : b p.2 ∈ c.target := c.map_source hs'.self_of_nhds
  have hd : DifferentiableAt ℝ (p.1 ∘ c.symm) (b p.2) :=
    ((p.1.contDiffWithinAt_extChartAt (y := (0 : V)) ht (by simp)).contDiffAt
      (extChartAt_target_mem_nhds' ht)).differentiableAt (by simp)
  change (fderivWithin ℝ (p.1 ∘ c.symm) c.target (b p.2)).comp (fderiv ℝ b p.2) = _
  rw [fderivWithin_of_mem_nhds (extChartAt_target_mem_nhds' ht),
    ← fderiv_comp _ hd (hb'.differentiableAt one_ne_zero)]
  exact EventuallyEq.fderiv_eq (hs'.mono fun t ht' => congrArg p.1 (c.left_inv ht'))

end TopComb.Multijet
