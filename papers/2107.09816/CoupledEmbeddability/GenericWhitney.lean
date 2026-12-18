module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Strong

@[expose] public section

/-!
# The Whitney topology for the coupled embedding theorem

The weak Whitney topology of smooth vector-valued maps is Baire by completeness and
metrizability. On a compact source it agrees with the strong Whitney topology. Smooth
one-parameter families of perturbations are continuous in this topology.
-/

noncomputable section

open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney Uniformity
open Filter Topology

namespace CoupledEmbeddability

variable {E H X V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The smooth maps on a sigma-compact manifold to a Banach space form a Baire space in the
weak Whitney topology. -/
theorem baireSpace_smoothMaps [IsManifold I ∞ X] [LocallyCompactSpace E] [SigmaCompactSpace X]
    [CompleteSpace V] : BaireSpace C^∞⟮I, X; 𝓘(ℝ, V), V⟯ := by
  let S := C^∞⟮I, X; 𝓘(ℝ, V), V⟯
  let _ : TopologicalSpace.MetrizableSpace S :=
    ContMDiffMap.metrizableSpace_manifoldWeakWhitney_of_sigmaCompact
  let _ : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  let _ : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  let _ : (𝓤 S).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : CompleteSpace S := ContMDiffMap.completeSpace_manifoldWeakWhitney
  infer_instance

/-- Perturb a smooth map in the target direction `v` with scalar coefficient `ψ`. -/
def whitneyPerturb (f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯) (ψ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (v : V) : C^∞⟮I, X; 𝓘(ℝ, V), V⟯ :=
  ⟨fun x => f x + ψ x • v, f.contMDiff.add (ψ.contMDiff.smul contMDiff_const)⟩

@[simp] theorem whitneyPerturb_apply (f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯)
    (ψ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (v : V) (x : X) :
    whitneyPerturb f ψ v x = f x + ψ x • v := rfl

@[simp] theorem whitneyPerturb_zero (f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯)
    (ψ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : whitneyPerturb f ψ 0 = f := by
  ext x
  simp

/-- The perturbation is continuous in its parameter for the weak Whitney topology. -/
theorem continuous_whitneyPerturb [IsManifold I ∞ X] (f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯)
    (ψ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : Continuous (whitneyPerturb f ψ) := by
  apply ContMDiff.continuous_manifoldWeakWhitney (I' := 𝓘(ℝ, V))
  change ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, V) ∞ (fun p : V × X => f p.2 + ψ p.2 • p.1)
  exact (f.contMDiff.comp contMDiff_snd).add
    ((ψ.contMDiff.comp contMDiff_snd).smul contMDiff_fst)

/-- As the perturbation parameter tends to zero, the perturbed map tends to the original one. -/
theorem tendsto_whitneyPerturb_zero [IsManifold I ∞ X] (f : C^∞⟮I, X; 𝓘(ℝ, V), V⟯)
    (ψ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : Tendsto (whitneyPerturb f ψ) (𝓝 0) (𝓝 f) := by
  simpa only [whitneyPerturb_zero] using (continuous_whitneyPerturb f ψ).tendsto 0

end CoupledEmbeddability
