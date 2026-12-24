module

public import TopComb.TransformationGroups.SmoothBundles.HomogeneousBundle
public import TopComb.TransformationGroups.SmoothTubes.GBundle

/-!
# The two predicates for smooth `G`-vector bundles

The predicates `TopComb.IsSmoothGVectorBundle` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Section VI.2 (p. 303)) and `TopComb.IsSmoothEquivariantVectorBundle`
(T. tom Dieck, *Transformation Groups*, p. 67) state that a group `G` acts smoothly on the total
space of a smooth vector bundle and that every element of `G` maps fibres linearly to fibres.
The first one requires that the map `G × E → E` is smooth, the second one uses the class
`ContMDiffSMul`.

* `TopComb.isSmoothGVectorBundle_iff_isSmoothEquivariantVectorBundle`: they are equivalent.
-/

@[expose] public section

open Bundle Manifold

open scoped ContDiff Manifold

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [MulAction G B]
  [MulAction G (TotalSpace F E)]

/-- **Smooth `G`-vector bundles.** The two predicates for a vector bundle with a smooth action of
`G` on the total space by maps which are linear on the fibres are equivalent. -/
theorem isSmoothGVectorBundle_iff_isSmoothEquivariantVectorBundle :
    IsSmoothGVectorBundle IG IB G F E ↔ IsSmoothEquivariantVectorBundle IG IB F E G :=
  ⟨fun h => ⟨⟨h.contMDiff_smul⟩, h.exists_linearMap⟩,
    fun h => ⟨h.exists_linearMap, h.contMDiffSMul.contMDiff_smul⟩⟩

end TopComb
