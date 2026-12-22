module

public import KushkuleyBalanov.Chapter3.ThomTube
public import TopComb.Index.EquivHopf.BundleChart
public import TopComb.Index.EquivHopf.IntBundleThom

/-!
# Chapter 3, §3.2. The cap formula for oriented vector bundles

Use a model orientation and its chosen homological generator to normalize
the integral Thom class. The orientation convention on the total space
orders the fibre before the base in a positive trivialization.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module Bundle TauCeti Topology TopComb.EquivHopf

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {N E F : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Z : N → Type} [TopologicalSpace (TotalSpace F Z)]
  [∀ b, AddCommMonoid (Z b)] [∀ b, Module ℝ (Z b)] [∀ b, TopologicalSpace (Z b)]
  [FiberBundle F Z] [VectorBundle ℝ F Z]
  [T2Space (TotalSpace F Z)] [ChartedSpace (F × E) (TotalSpace F Z)]
  {ι : Type*} [Fintype ι] (v : VectorBundleOrientation F Z ι)
  (ω : Orientation ℝ F ι) (s : HomologicalOrientation F F (finrank ℝ F))
  (o : HomologicalOrientation N E (finrank ℝ E))
  (w : HomologicalOrientation (TotalSpace F Z) (F × E) (finrank ℝ (F × E)))

/-- A positive local frame and base chart in which the total orientation
pairs positively with the product of the normal and base generators. -/
def NormalFirstAt (x : N) : Prop :=
  ∃ (e : Trivialization F (TotalSpace.proj : TotalSpace F Z → N)) (_ : e.IsLinear ℝ)
    (g : C(E, N)) (hg : IsOpenEmbedding g) (_ : g 0 = x) (h : ∀ y, g y ∈ e.baseSet),
    e.mapOrientation ι (h 0) (v (g 0)) = ω ∧
    CupOriented Module.finrank_prod.symm (s 0) (o.comap hg 0)
      (w.comap (j := bundleChart e hg h) (isOpenEmbedding_bundleChart e hg h) (0, 0))

/-- **Lemma 3.2 for an oriented real vector bundle**. Use the integral
Thom class normalized by the model generator. Its cap along the zero
section is the image of the fundamental class of the base. -/
theorem lemma_3_2_bundle (hι : Fintype.card ι = finrank ℝ F)
    {A : Set N} (hA : IsCompact A) (h : ∀ x ∈ A, NormalFirstAt v ω s o w x) :
    retractCap (bundleProjection F Z) (bundleZeroSection F Z) (bundleProjection_leftInverse F Z)
        hA.isClosed Module.finrank_prod.symm
        (intBundleThom v hι ω ((s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)))
        (w.fundamentalClassOn rfl (hA.image (bundleZeroSection F Z).continuous)) =
      TopPair.singularHomologyMap
        (retractSection (bundleProjection F Z) (bundleZeroSection F Z)
          (bundleProjection_leftInverse F Z) A) intCoeff (finrank ℝ E)
        (o.fundamentalClassOn rfl hA) := by
  refine lemma_3_2 _ _ _ o w _ hA ?_ (bundleContraction F Z) (bundleProjection_contraction F Z)
  intro x hx
  obtain ⟨e, hl, g, hg, he, hu, hor, hc⟩ := h x hx
  refine ⟨s, g, hg, he, bundleChart e hg hu, isOpenEmbedding_bundleChart e hg hu,
    bundleChart_zero e hg hu, bundleChart_proj e hg hu, ?_, hc⟩
  exact intBundleThom_restrict v hι ω _ e (hu 0) hor _ _ fun _ => rfl

end KushkuleyBalanov
