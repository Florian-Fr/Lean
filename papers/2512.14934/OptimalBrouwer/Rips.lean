module

public import OptimalBrouwer.Approximation
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

@[expose] public section

/-!
# Vietoris--Rips maps induced by epsilon-continuous functions

At a nonnegative scale `r`, the Vietoris--Rips complex has all points as
vertices and the nonempty finite sets of pairwise distances at most `r` as
faces. Compactness supplies a uniform scale at which an epsilon-continuous
vertex map is simplicial. Its affine extension to the weak geometric
realizations is continuous, even though the original vertex map need not be.

The exact target scale `ε` is available. The paper's Lemma 2, with target
scale `ε + γ`, follows by enlarging the target complex.
-/

noncomputable section

open Set Metric
open scoped Topology Classical NNReal

namespace OptimalBrouwer

/-- The Vietoris--Rips complex with the paper's closed distance threshold.
The scale is nonnegative so that every singleton is a face. -/
def vietorisRips (X : Type*) [PseudoMetricSpace X] (r : ℝ≥0) :
    AbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hdiam⟩
    exact ⟨hne, fun τ hτσ hτ => ⟨hτ, fun x hx y hy => hdiam x (hτσ hx) y (hτσ hy)⟩⟩
  singleton_mem := by
    intro x
    simp

@[simp] theorem mem_vietorisRips {X : Type*} [PseudoMetricSpace X]
    {r : ℝ≥0} {σ : Finset X} :
    σ ∈ vietorisRips X r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r :=
  Iff.rfl

/-- The face condition is exactly the closed extended-diameter condition. -/
theorem mem_vietorisRips_iff_ediam_le {X : Type*} [PseudoMetricSpace X]
    {r : ℝ≥0} {σ : Finset X} :
    σ ∈ vietorisRips X r ↔
      σ.Nonempty ∧ Metric.ediam (σ : Set X) ≤ ENNReal.ofReal r := by
  rw [mem_vietorisRips, Metric.ediam_le_iff]
  constructor
  · rintro ⟨hne, hdiam⟩
    refine ⟨hne, fun x hx y hy => ?_⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hdiam x hx y hy)
  · rintro ⟨hne, hdiam⟩
    refine ⟨hne, fun x hx y hy => ?_⟩
    have hd := hdiam x hx y hy
    rw [edist_dist] at hd
    exact (ENNReal.ofReal_le_ofReal_iff r.property).mp hd

/-- Increasing the scale includes the Vietoris--Rips complexes. -/
theorem vietorisRips_mono {X : Type*} [PseudoMetricSpace X] {r s : ℝ≥0}
    (hrs : r ≤ s) : vietorisRips X r ≤ vietorisRips X s := by
  intro σ hσ
  exact ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans hrs⟩

/-- A uniform small-ball image bound makes the original function a
simplicial map at every smaller source scale. -/
def ripsMapOfUniformBallBound {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) {δ : ℝ} {ε : ℝ≥0}
    (hf : ∀ x, Metric.ediam (f '' Metric.ball x δ) ≤ ENNReal.ofReal ε)
    (α : ℝ≥0) (hα : (α : ℝ) < δ) :
    PreAbstractSimplicialComplex.SimplicialMap
      (vietorisRips X α).toPreAbstractSimplicialComplex
      (vietorisRips Y ε).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' := by
    intro σ hσ
    obtain ⟨a, ha⟩ := hσ.1
    refine ⟨Finset.image_nonempty.mpr hσ.1, ?_⟩
    rintro _ hx _ hy
    obtain ⟨x, hxσ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hyσ, rfl⟩ := Finset.mem_image.mp hy
    have hxball : x ∈ Metric.ball a δ := (hσ.2 x hxσ a ha).trans_lt hα
    have hyball : y ∈ Metric.ball a δ := (hσ.2 y hyσ a ha).trans_lt hα
    have hd : edist (f x) (f y) ≤ ENNReal.ofReal ε :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hxball)
        (mem_image_of_mem f hyball)).trans (hf a)
    rw [edist_dist] at hd
    exact (ENNReal.ofReal_le_ofReal_iff ε.property).mp hd

@[simp] theorem ripsMapOfUniformBallBound_apply
    {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) {δ : ℝ} {ε : ℝ≥0}
    (hf : ∀ x, Metric.ediam (f '' Metric.ball x δ) ≤ ENNReal.ofReal ε)
    (α : ℝ≥0) (hα : (α : ℝ) < δ) (x : X) :
    ripsMapOfUniformBallBound f hf α hα x = f x := rfl

/-- The exact-scale form of Lemma 2: compactness makes an epsilon-continuous
map simplicial from every sufficiently small Rips complex into the Rips
complex at scale `ε` itself. The source scale may even be zero. -/
theorem IsEpsContinuous.exists_rips_simplicialMap
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} (hε : 0 ≤ ε) {f : X → Y} (hf : IsEpsContinuous ε f) :
    ∃ δ > 0, ∀ α : ℝ≥0, (α : ℝ) < δ →
      ∃ F : PreAbstractSimplicialComplex.SimplicialMap
        (vietorisRips X α).toPreAbstractSimplicialComplex
        (vietorisRips Y ⟨ε, hε⟩).toPreAbstractSimplicialComplex,
        ∀ x, F x = f x := by
  obtain ⟨δ, hδ, hbound⟩ := hf.exists_uniform_ball_image_ediam_le
  exact ⟨δ, hδ, fun α hα => ⟨ripsMapOfUniformBallBound f hbound α hα, fun _ => rfl⟩⟩

/-- Lemma 2 in the paper's scales. The function on vertices sends each
finite face to exactly its image under `f`; Tau Ceti's realization functor
then supplies a continuous affine extension to the weak realizations. -/
theorem IsEpsContinuous.rips_lemma
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    {ε γ : ℝ} (hε : 0 ≤ ε) {f : X → Y} (hf : IsEpsContinuous ε f) (hγ : 0 < γ) :
    ∃ δ > 0, ∀ (α : ℝ) (hα : 0 < α), α < δ →
      ∃ F : PreAbstractSimplicialComplex.SimplicialMap
        (vietorisRips X ⟨α, hα.le⟩).toPreAbstractSimplicialComplex
        (vietorisRips Y ⟨ε + γ, add_nonneg hε hγ.le⟩).toPreAbstractSimplicialComplex,
        (∀ x, F x = f x) ∧
        ∃ G : C(AbstractSimplicialComplex.Realization (vietorisRips X ⟨α, hα.le⟩),
          AbstractSimplicialComplex.Realization
            (vietorisRips Y ⟨ε + γ, add_nonneg hε hγ.le⟩)),
          G = F.realizationMap ∧
          ∀ x, G (AbstractSimplicialComplex.vertex (vietorisRips X ⟨α, hα.le⟩) x) =
            AbstractSimplicialComplex.vertex
              (vietorisRips Y ⟨ε + γ, add_nonneg hε hγ.le⟩) (f x) := by
  obtain ⟨δ, hδ, hmap⟩ :=
    (hf.mono (le_add_of_nonneg_right hγ.le)).exists_rips_simplicialMap
      (add_nonneg hε hγ.le)
  refine ⟨δ, hδ, fun α hα hαδ => ?_⟩
  obtain ⟨F, hF⟩ := hmap ⟨α, hα.le⟩ hαδ
  refine ⟨F, hF, F.realizationMap, rfl, fun x => ?_⟩
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex, hF]

end OptimalBrouwer
