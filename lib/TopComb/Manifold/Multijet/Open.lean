module

public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import TopComb.Manifold.Multijet.Evaluation
public import TopComb.Manifold.Multijet.Regular

/-! # Openness of finite evaluation tests

A tuple of moving evaluations can be followed by a fixed linear map and compared with a
smooth reference map. Its regular zero condition is open jointly in the smooth map, with
the weak Whitney topology, and the point of the test manifold.
-/

@[expose] public section

open Filter
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace TopComb.Multijet

variable {ι W X V V' : Type*}

/-- Values of a map at a tuple of points depending on a parameter. -/
def sectionMap (a : ι → W → X) (f : X → V) (w : W) : ι → V := fun i => f (a i w)

variable [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Compare a linear combination of the values with a reference map. -/
def testMap (a : ι → W → X) (A : (ι → V) →L[ℝ] V') (b : W → V') (f : X → V) (w : W) : V' :=
  A (sectionMap a f w) - b w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ L G}
  [TopologicalSpace W] [ChartedSpace G W]
  {a : ι → W → X} {b : W → V'} {f : X → V}

/-- Smoothness of the tuple of evaluations on the test manifold. -/
theorem contMDiff_sectionMap (ha : ∀ i, ContMDiff K I ∞ (a i))
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    ContMDiff K 𝓘(ℝ, ι → V) ∞ (sectionMap a f) :=
  contMDiff_pi_module_iff.mpr fun i => hf.comp (ha i)

/-- Smoothness of the comparison on the test manifold. -/
theorem contMDiff_testMap (ha : ∀ i, ContMDiff K I ∞ (a i)) (A : (ι → V) →L[ℝ] V')
    (hb : ContMDiff K 𝓘(ℝ, V') ∞ b) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    ContMDiff K 𝓘(ℝ, V') ∞ (testMap a A b f) :=
  (A.contDiff.contMDiff.comp (contMDiff_sectionMap ha hf)).sub hb

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X]
  [K.Boundaryless] [IsManifold K ∞ W]

/-- The first derivative of the test in a fixed chart depends continuously on the map
and the chart coordinates. -/
theorem continuousAt_fderiv_testMap (ha : ∀ i, ContMDiff K I ∞ (a i))
    (A : (ι → V) →L[ℝ] V') (hb : ContMDiff K 𝓘(ℝ, V') ∞ b)
    (w : W) (g : C^∞⟮I, X; 𝓘(ℝ, V), V⟯) :
    ContinuousAt (fun p : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ × L =>
      fderiv ℝ (testMap a A b p.1 ∘ (extChartAt K w).symm) p.2) (g, extChartAt K w w) := by
  let c := extChartAt K w
  let D (p : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ × L) (i : ι) :=
    fderiv ℝ (p.1 ∘ a i ∘ c.symm) p.2
  have ht : c.target ∈ 𝓝 (c w) := extChartAt_target_mem_nhds w
  have hc := contMDiffOn_extChartAt_symm (I := K) (n := ∞) w
  have hD : ContinuousAt D (g, c w) :=
    continuousAt_pi.mpr fun i => continuousAt_fderiv_eval_comp (I := I) (a i ∘ c.symm) (c w)
      (((ha i).comp_contMDiffOn hc).contMDiffAt ht) g
  have hπ := (ContinuousLinearMap.piEquivL ℝ L (fun _ : ι => V)).continuous.continuousAt.comp hD
  have hb' := (hb.comp_contMDiffOn hc).contDiffOn
  apply (((continuousAt_const (y := A)).clm_comp hπ).sub
    (((hb'.contDiffAt ht).continuousAt_fderiv (by simp)).comp_of_eq continuousAt_snd rfl)).congr
  filter_upwards [continuousAt_snd.preimage_mem_nhds ht] with p hp
  have ht' : c.target ∈ 𝓝 p.2 := extChartAt_target_mem_nhds' hp
  have hi (i : ι) : HasFDerivAt (p.1 ∘ a i ∘ c.symm) (D p i) p.2 :=
    (((p.1.contMDiff.comp (ha i)).comp_contMDiffOn hc).contDiffOn.contDiffAt ht').differentiableAt
      (by simp) |>.hasFDerivAt
  exact ((A.hasFDerivAt.comp p.2 (hasFDerivAt_pi.mpr hi)).sub
    ((hb'.contDiffAt ht').differentiableAt (by simp)).hasFDerivAt).fderiv.symm

/-- Joint openness of the condition that the test is regular whenever it vanishes. -/
theorem isOpen_testMap [FiniteDimensional ℝ V'] (ha : ∀ i, ContMDiff K I ∞ (a i))
    (A : (ι → V) →L[ℝ] V') (hb : ContMDiff K 𝓘(ℝ, V') ∞ b) :
    IsOpen {p : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ × W | testMap a A b p.1 p.2 = 0 →
      TauCeti.IsRegularPoint K 𝓘(ℝ, V') (testMap a A b p.1) p.2} := by
  refine isOpen_nonzero_or_regular K (fun g : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ => testMap a A b g)
    (fun g => contMDiff_testMap ha A hb g.contMDiff) ?_ (continuousAt_fderiv_testMap ha A hb)
  have h : Continuous (fun p : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ × W => sectionMap a p.1 p.2) :=
    continuous_pi fun i => continuous_fst.eval ((ha i).continuous.comp continuous_snd)
  exact (A.continuous.comp h).sub (hb.continuous.comp continuous_snd)

end TopComb.Multijet
