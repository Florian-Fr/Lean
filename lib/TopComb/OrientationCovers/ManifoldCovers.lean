module

public import TopComb.FramedManifolds.TopClass
public import TopComb.OddFunctionTubes.TubeModel
public import TopComb.OrientationCovers.OddCuts
public import TopComb.OrientationCovers.OrientationClass

@[expose] public section

/-!
# The orientation cover of a normal bundle, with cut data

Let `Y` be a compact subset of a finite-dimensional space with smooth parametrizations of a fixed
dimension near each of its points, that is, a closed smooth submanifold, and let `ν` be the bundle
of the images of a continuous family of idempotents of constant rank `r` over `Y`. The cover of the
orientations of `ν` has finite-dimensional cohomology with coefficients in a field
(`TopComb.OrientationCovers.IsFreeDoubleCover.finiteDimensional_absH`), and
`TopComb.OrientationCovers.exists_orientationCover_cut` collects the cover, its involution, the
class of the pulled-back bundle and the cut data of a regular odd function.
-/

noncomputable section

open Set Topology Module
open TopComb.FramedManifolds TopComb.InvolutionSignature TopComb.OddFunctionTubes

namespace TopComb.OddFunctionTubes

/-- **Linear change of the parameters** of a smooth parametrization. -/
theorem IsSubsetParam.comp_linear {V T T' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup T'] [NormedSpace ℝ T'] {S : Set V} {x : V} {P : OpenPartialHomeomorph T S}
    (h : IsSubsetParam S x P) (L : T' ≃L[ℝ] T) :
    IsSubsetParam S x (L.toHomeomorph.toOpenPartialHomeomorph.trans P) := by
  have hL : Filter.Tendsto L (𝓝 0) (𝓝 0) := L.map_zero ▸ L.continuous.tendsto 0
  obtain ⟨l, h₁, h₂⟩ := h.exists_leftInverse
  refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, fun s => L.symm (l s), ?_, ?_⟩
  · change L 0 ∈ P.source
    rw [map_zero]
    exact h.zero_mem
  · change (P (L 0) : V) = x
    rw [map_zero]
    exact h.apply_zero
  · filter_upwards [hL.eventually h.eventually_contDiffAt] with t ht
    exact ht.comp t L.contDiff.contDiffAt
  · filter_upwards [h₁] with s hs
    exact L.symm.contDiff.contDiffAt.comp s hs
  · filter_upwards [hL.eventually h₂] with t ht
    exact (congrArg L.symm ht).trans (L.symm_apply_apply t)

/-- Smooth parametrizations of dimension `dim T` can be taken with the parameter space `T`. -/
theorem IsSubsetParam.exists_of_finrank_eq {V T T' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup T'] [NormedSpace ℝ T'] [FiniteDimensional ℝ T']
    {S : Set V} {x : V} {P : OpenPartialHomeomorph T' S} (h : IsSubsetParam S x P)
    (hT : finrank ℝ T' = finrank ℝ T) :
    ∃ P' : OpenPartialHomeomorph T S, IsSubsetParam S x P' :=
  ⟨_, h.comp_linear (ContinuousLinearEquiv.ofFinrankEq hT.symm)⟩

/-- **Parametrizations of the critical set of an odd function**: if the normal spaces `ν_y` have the
dimension `r` and the tangent spaces of `W` have the dimension `d + 2r`, then the set `Y` has smooth
parametrizations by `ℝᵈ`. -/
theorem TubeModel.exists_isSubsetParam_euclidean {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {σ : V →L[ℝ] V} {R : V → V} {g : V → ℝ}
    {Y : Set V} (M : TubeModel σ R g Y) {y : V} (hy : y ∈ Y) {d r : ℕ}
    (hr : finrank ℝ (fixedVectors (normalProj σ R y)) = r)
    (hd : finrank ℝ (fixedVectors (fderiv ℝ R y)) = d + 2 * r) :
    ∃ P : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) Y, IsSubsetParam Y y P := by
  obtain ⟨T, P, hP, -, -, hT⟩ := M.exists_isSubsetParam hy
  refine hP.exists_of_finrank_eq ?_
  rw [finrank_euclideanSpace_fin]
  omega

end TopComb.OddFunctionTubes

namespace TopComb.OrientationCovers

variable {Y' V T : Type} [TopologicalSpace Y'] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {Y : Set V} {p : C(Y', Y)} {τ : C(Y', Y')}

/-- A double cover of a subset with parametrizations is locally homeomorphic to the parameter
space. -/
@[instance_reducible]
def IsFreeDoubleCover.chartedSpace (h : IsFreeDoubleCover p τ)
    (P : Y → OpenPartialHomeomorph T Y) (hP : ∀ y, y ∈ (P y).target) : ChartedSpace T Y' :=
  let e (x : Y') := (h.isCoveringMap.isLocalHomeomorph x).choose
  have he (x : Y') : x ∈ (e x).source ∧ ⇑p = ⇑(e x) :=
    (h.isCoveringMap.isLocalHomeomorph x).choose_spec
  { atlas := range fun x => (e x).trans (P (p x)).symm
    chartAt := fun x => (e x).trans (P (p x)).symm
    mem_chart_source := fun x => ⟨(he x).1, by
      change e x x ∈ (P (p x)).target
      rw [← (he x).2]
      exact hP _⟩
    chart_mem_atlas := fun x => ⟨x, rfl⟩ }

/-- **The cohomology of a double cover of a closed submanifold** with coefficients in a field is
finite-dimensional. -/
theorem IsFreeDoubleCover.finiteDimensional_absH [FiniteDimensional ℝ T] [CompactSpace Y']
    [T2Space Y'] (h : IsFreeDoubleCover p τ)
    (hYs : ∀ y ∈ Y, ∃ P : OpenPartialHomeomorph T Y, IsSubsetParam Y y P) (k : Type) [Field k]
    (m : ℕ) : FiniteDimensional k (AbsH k Y' m) := by
  choose P hP using fun y : Y => hYs y y.2
  let _ := h.chartedSpace P fun y => by
    have h₁ := (P y).map_source (hP y).zero_mem
    rwa [Subtype.ext (hP y).apply_zero] at h₁
  exact FramedManifolds.finiteDimensional_absH k Y' T m

/-- **The orientation cover of a bundle over a closed submanifold, with cut data.** Let `Y` be a
compact subset of `V` with smooth parametrizations by `T` near each of its points, and `Q` a
continuous family over `Y` of idempotents of rank `r = dim F` on a
finite-dimensional space. There are

* a compact Hausdorff double cover `p : Y' → Y` with a free involution `τ`,
* a class `Θ` in the cohomology of degree `r` of the pull-back of the bundle of the images of `Q`
  relative to its nonzero vectors, nonzero on each fibre, that `(b, v) ↦ (τ b, v)` carries to `-Θ`,
* cut data on `Y'` with the involution `τ`, without an invariant part and without a neighbourhood of
  infinity, such that `core` detects the classes of `low`,

and `Y'` has finite-dimensional real cohomology. -/
theorem exists_orientationCover_cut {F : Type} [FiniteDimensional ℝ V] [FiniteDimensional ℝ T]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (hY : IsCompact Y)
    (hYs : ∀ y ∈ Y, ∃ P : OpenPartialHomeomorph T Y, IsSubsetParam Y y P) (Q : C(Y, W →L[ℝ] W))
    (hQ : ∀ y, IsIdempotentElem (Q y))
    (hr : ∀ y, finrank ℝ (Q y : W →ₗ[ℝ] W).range = finrank ℝ F) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : CompactSpace Y') (_ : T2Space Y') (p : C(Y', Y))
      (τ : C(Y', Y')) (h : IsFreeDoubleCover p τ)
      (Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) (finrank ℝ F))
      (c : Cut Y'), IsNonzeroOnFibres F Θ ∧
        pairPull (bundleDeck Q h.proj_invol) (mapsTo_bundleDeck _) (finrank ℝ F) Θ = -Θ ∧
        c.T = τ ∧ c.part = ∅ ∧ c.fin = ∅ ∧
        (∀ (K : Type) [CommRing K] (m : ℕ), c.Detects K m) ∧
        ∀ m, FiniteDimensional ℝ (AbsH ℝ Y' m) := by
  have := isCompact_iff_compactSpace.1 hY
  obtain ⟨Y', i₁, i₂, i₃, p, τ, h, Θ, hΘ, hτΘ⟩ := exists_orientationCover (F := F) Q hQ hr
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := h.exists_cut hY hYs
  exact ⟨Y', i₁, i₂, i₃, p, τ, h, Θ, c, hΘ, hτΘ, h₁, h₂, h₃, h₄,
    fun m => h.finiteDimensional_absH hYs ℝ m⟩

end TopComb.OrientationCovers
