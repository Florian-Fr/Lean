module

public import TopComb.Index.EquivHopf.BundleRetraction

/-!
# Normal-first coordinates in a vector bundle

A linear trivialization over an open coordinate chart yields an open
embedding of the model fibre times the base model into the total space.
-/

@[expose] public section

noncomputable section

open Bundle Topology Set

namespace TopComb.EquivHopf

variable {N E F : Type} [TopologicalSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace E]
  {Z : N → Type} [TopologicalSpace (TotalSpace F Z)]
  [∀ b, AddCommMonoid (Z b)] [∀ b, Module ℝ (Z b)] [∀ b, TopologicalSpace (Z b)]
  [FiberBundle F Z] [VectorBundle ℝ F Z]
  (e : Trivialization F (Bundle.TotalSpace.proj : TotalSpace F Z → N)) [e.IsLinear ℝ]
  {g : C(E, N)} (hg : IsOpenEmbedding g) (h : ∀ y, g y ∈ e.baseSet)

omit [VectorBundle ℝ F Z] in
include hg in
/-- The chart is open by restriction of the inverse trivialization. -/
theorem isOpenEmbedding_bundleChart :
    IsOpenEmbedding (fun z : F × E => TotalSpace.mk' F (g z.2)
      ((e.continuousLinearEquivAt ℝ _ (h z.2)).symm z.1)) := by
  let a := e.toOpenPartialHomeomorph.symm
  let f : F × E → a.source := fun z => ⟨(g z.2, z.1), e.mk_mem_target.mpr (h z.2)⟩
  have hf : IsOpenEmbedding f := by
    apply (a.open_source.isOpenEmbedding_subtypeVal.of_comp_iff f).mp
    exact (hg.prodMap IsOpenEmbedding.id).comp (Homeomorph.prodComm F E).isOpenEmbedding
  have he : (a.source.domRestrict a) ∘ f = fun z : F × E =>
      TotalSpace.mk' F (g z.2) ((e.continuousLinearEquivAt ℝ _ (h z.2)).symm z.1) := by
    funext z
    exact e.symm_apply_eq_mk_continuousLinearEquivAt_symm (g z.2) (h z.2) z.1
  rw [← he]
  exact a.isOpenEmbedding_restrict.comp hf

/-- Lift an open base chart to normal-first coordinates on the total space. -/
def bundleChart : C(F × E, TotalSpace F Z) :=
  ⟨_, (isOpenEmbedding_bundleChart e hg h).continuous⟩

/-- Zero normal coordinate is the zero section. -/
theorem bundleChart_zero (y : E) :
    bundleChart e hg h (0, y) = bundleZeroSection F Z (g y) :=
  congrArg (TotalSpace.mk' F (g y)) (map_zero (e.continuousLinearEquivAt ℝ _ (h y)).symm)

omit [VectorBundle ℝ F Z] in
/-- The base coordinate is the bundle projection. -/
theorem bundleChart_proj (z : F × E) :
    bundleProjection F Z (bundleChart e hg h z) = g z.2 := rfl

end TopComb.EquivHopf
