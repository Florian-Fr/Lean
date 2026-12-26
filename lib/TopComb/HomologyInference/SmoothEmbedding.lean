module

public import TopComb.HomologyInference.SymmetricNormals
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Reconstruction of submanifolds from a sample

Let `f : M → ℝᵈ` be a `Cⁿ` embedding, `n ≥ 1`, of a manifold `M` without boundary, so that
`X = range f` is a submanifold of `ℝᵈ`.

* `hasSymmetricTangents_range`: the tangent cone of `X` at `f m` is symmetric. It is the image of
  the derivative of `f` in the chart about `m` (`posTangentConeAt_range_eq`).
* `deformsOnto_thickening_range`: **reconstruction of a submanifold.** If `X` has reach at least
  `τ > 0` and `S ⊆ X` is a set such that every point of `X` has distance at most `(2 - √2) τ` from
  `S`, then the union of the open balls of radius `√(4 √2 - 5) τ` about the points of `S`
  deformation retracts to `X`. So it is homotopy equivalent to `M`
  (`nonempty_homotopyEquiv_of_range`).
* `deformsOnto_thickening_range_of_le`: the version for a sample with noise.

The theorems of P. Niyogi, S. Smale and S. Weinberger, *Finding the homology of submanifolds with
high confidence from random samples* (2008), are for compact submanifolds; the constants here are
those of arXiv:2206.10485.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Asymptotics Manifold
open scoped RealInnerProductSpace ContinuousMap ContDiff

namespace TopComb.HomologyInference

variable {d : ℕ} {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))} {τ ε η : ℝ}

/-- The derivative of a map from a manifold without boundary in the chart about a point. -/
private theorem exists_hasFDerivAt_chart [I.Boundaryless] {m : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f m) :
    ∃ D : E' →L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt (f ∘ (extChartAt I m).symm) D (extChartAt I m m) ∧
      (Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f m) →
        Function.Injective D) := by
  have h := hf.hasMFDerivAt.2
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h
  refine ⟨_, by simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp] using h, fun hinj => ?_⟩
  intro a b hab
  exact (tangentSpaceCastModel I m).symm.injective
    (hinj ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (f m)).injective hab))

/-- The tangent cone at `f m` contains the image of the derivative of `f` in the chart about `m`. -/
private theorem mem_posTangentConeAt_range {m : M} {D : E' →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : HasFDerivAt (f ∘ (extChartAt I m).symm) D (extChartAt I m m)) (w : E') :
    D w ∈ posTangentConeAt (range f) (f m) := by
  set g := f ∘ (extChartAt I m).symm
  have hgm : g (extChartAt I m m) = f m := by simp [g]
  have hl : HasDerivAt (fun t : ℝ => g (extChartAt I m m + t • w)) (D w) 0 := by
    have hline : HasDerivAt (fun t : ℝ => extChartAt I m m + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (extChartAt I m m)
    have h' : HasFDerivAt g D (extChartAt I m m + (0 : ℝ) • w) := by simpa using h
    exact h'.comp_hasDerivAt 0 hline
  have hs := hl.tendsto_slope_zero_right
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => Real.toNNReal t⁻¹)
    (fun t => g (extChartAt I m m + t • w) - f m) ?_ ?_ ?_
  · have := (hl.continuousAt.tendsto.sub_const (f m)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_smul, add_zero, hgm, sub_self] at this
  · refine Eventually.of_forall fun t => ?_
    rw [add_sub_cancel]
    exact ⟨_, rfl⟩
  · refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 (le_of_lt ht)), zero_add, zero_smul,
      add_zero, hgm]

/-- For an embedding `f` whose derivative in the chart about `m` is injective, the tangent cone of
the image at `f m` is contained in the image of this derivative. -/
private theorem posTangentConeAt_range_subset (hemb : IsEmbedding f) {m : M}
    {D : E' →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : HasFDerivAt (f ∘ (extChartAt I m).symm) D (extChartAt I m m))
    (hinj : Function.Injective D) : posTangentConeAt (range f) (f m) ⊆ range D := by
  intro v hv
  set g := f ∘ (extChartAt I m).symm
  have hgm : g (extChartAt I m m) = f m := by simp [g]
  obtain ⟨ι, l, hl, c, e, he, hmem, hce⟩ := exists_fun_of_mem_tangentConeAt hv
  -- points of `M` over the approximating points
  have hex : ∀ n, ∃ y : M, f m + e n ∈ range f → f y = f m + e n := fun n => by
    by_cases hn : f m + e n ∈ range f
    · exact ⟨hn.choose, fun _ => hn.choose_spec⟩
    · exact ⟨m, fun hn' => (hn hn').elim⟩
  choose y hy using hex
  have hyt : Tendsto y l (𝓝 m) := by
    rw [hemb.tendsto_nhds_iff]
    have h1 : Tendsto (fun n => f m + e n) l (𝓝 (f m)) := by simpa using he.const_add (f m)
    exact h1.congr' (hmem.mono fun n hn => (hy n hn).symm)
  set ξ : ι → E' := fun n => extChartAt I m (y n) - extChartAt I m m with hξ
  have hξt : Tendsto (fun n => extChartAt I m (y n)) l (𝓝 (extChartAt I m m)) :=
    (continuousAt_extChartAt m).tendsto.comp hyt
  have hsrc : ∀ᶠ n in l, y n ∈ (extChartAt I m).source :=
    hyt.eventually (extChartAt_source_mem_nhds m)
  have hlo : (fun n => e n - D (ξ n)) =o[l] ξ := by
    refine (h.isLittleO.comp_tendsto hξt).congr' ?_ (Eventually.of_forall fun n => rfl)
    filter_upwards [hmem, hsrc] with n hn hs
    have : g (extChartAt I m (y n)) = f m + e n := by
      simp only [g, Function.comp_apply, (extChartAt I m).left_inv hs, hy n hn]
    simp only [Function.comp_apply, this, hgm, add_sub_cancel_left, hξ]
  have hfin : FiniteDimensional ℝ E' :=
    FiniteDimensional.of_injective (D : E' →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) hinj
  obtain ⟨K, -, hK⟩ := (D : E' →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hO : ξ =O[l] fun n => D (ξ n) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun n => ?_)
    simpa using hK.le_mul_dist (ξ n) 0
  have heq : (fun n => e n) ~[l] fun n => D (ξ n) := hlo.trans_isBigO hO
  have hsm : (fun n => (c n : ℝ) • e n) ~[l] fun n => (c n : ℝ) • D (ξ n) :=
    IsEquivalent.refl.smul heq
  have hlim : Tendsto (fun n => D ((c n : ℝ) • ξ n)) l (𝓝 v) := by
    simp only [map_smul]
    exact hsm.tendsto_nhds_iff.1 hce
  have hcl : IsClosed (range D) := by
    have := (LinearMap.range (D : E' →ₗ[ℝ] EuclideanSpace ℝ (Fin d))).isClosed_of_finiteDimensional
    convert this using 1
    ext y
    simp
  exact hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => mem_range_self _)

/-- **The tangent cone of a submanifold.** Let `f : M → ℝᵈ` be a topological embedding of a manifold
without boundary that is differentiable at `m` with injective differential. Then the tangent cone of
the image at `f m` is the image of the derivative of `f` in the chart about `m`. -/
theorem posTangentConeAt_range_eq [I.Boundaryless] (hemb : IsEmbedding f) {m : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f m)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f m)) :
    posTangentConeAt (range f) (f m) =
      range (fderiv ℝ (f ∘ (extChartAt I m).symm) (extChartAt I m m)) := by
  obtain ⟨D, hD, hDi⟩ := exists_hasFDerivAt_chart hf
  rw [hD.fderiv]
  exact (posTangentConeAt_range_subset hemb hD (hDi hinj)).antisymm
    (range_subset_iff.2 (mem_posTangentConeAt_range hD))

/-- **The tangent cones of a submanifold are symmetric.** Let `f : M → ℝᵈ` be a topological
embedding of a manifold without boundary that is differentiable with injective differentials. Then
the tangent cones of its image are symmetric. -/
theorem hasSymmetricTangents_range_of_injective [I.Boundaryless] (hemb : IsEmbedding f)
    (hf : MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f)
    (hinj : ∀ m, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f m)) :
    HasSymmetricTangents (range f) := by
  rintro _ ⟨m, rfl⟩ v hv
  rw [posTangentConeAt_range_eq hemb (hf m) (hinj m)] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  exact ⟨-w, map_neg _ _⟩

/-- The image of a `Cⁿ` embedding, `n ≥ 1`, of a manifold without boundary has symmetric tangent
cones. -/
theorem hasSymmetricTangents_range [I.Boundaryless] {n : ℕ∞ω} (hn : n ≠ 0)
    (hf : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) n f) :
    HasSymmetricTangents (range f) :=
  hasSymmetricTangents_range_of_injective hf.isEmbedding (hf.contMDiff.mdifferentiable hn)
    fun m => hf.isImmersion.mfderiv_injective hn m

/-- **Reconstruction of a submanifold from a sample.** Let `f : M → ℝᵈ` be a `Cⁿ` embedding,
`n ≥ 1`, of a manifold without boundary whose image `X` has reach at least `τ > 0`. Let `S ⊆ X` be
such that every point of `X` has distance at most `ε ≤ (2 - √2) τ` from a point of `S`. Then the
union of the open balls of radius `√(4 √2 - 5) τ` about the points of `S` deformation retracts to
`X`.

The constant `2 - √2` is the one of D. Attali et al., arXiv:2206.10485. -/
theorem deformsOnto_thickening_range [I.Boundaryless] {n : ℕ∞ω} (hn : n ≠ 0)
    (hf : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) n f)
    (h : HasReachAtLeast (range f) τ) (hτ : 0 < τ) (hε : 0 ≤ ε) (hSX : S ⊆ range f)
    (hXS : ∀ m, ∃ s ∈ S, dist (f m) s ≤ ε) (hc : ε ≤ (2 - √2) * τ) :
    DeformsOnto (thickening (√(4 * √2 - 5) * τ) S) (range f) :=
  deformsOnto_thickening_of_hasSymmetricTangents_of_subset h (hasSymmetricTangents_range hn hf) hτ
    hε hSX (forall_mem_range.2 hXS) hc

/-- **Reconstruction of a submanifold from a sample with noise.** Let `f : M → ℝᵈ` be a `Cⁿ`
embedding, `n ≥ 1`, of a manifold without boundary whose image `X` has reach at least `τ > 0`. Let
`S` be a set such that every point of `X` has distance at most `ε` from a point of `S` and every
point of `S` has distance at most `η ≤ τ` from a point of `X`. If
`ε² + (4 √2 - 5) τ² ≤ (τ - η)²`, then the union of the open balls of radius
`√((τ - η)² - (6 - 4 √2) τ²)` about the points of `S` deformation retracts to `X`. -/
theorem deformsOnto_thickening_range_of_le [I.Boundaryless] {n : ℕ∞ω} (hn : n ≠ 0)
    (hf : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) n f)
    (h : HasReachAtLeast (range f) τ) (hτ : 0 < τ) (hητ : η ≤ τ)
    (hXS : ∀ m, ∃ s ∈ S, dist (f m) s ≤ ε) (hS : ∀ s ∈ S, ∃ m, dist s (f m) ≤ η)
    (hc : ε ^ 2 + (4 * √2 - 5) * τ ^ 2 ≤ (τ - η) ^ 2) :
    DeformsOnto (thickening (√((τ - η) ^ 2 - (6 - 4 * √2) * τ ^ 2)) S) (range f) :=
  deformsOnto_thickening_of_hasSymmetricTangents_of_le h (hasSymmetricTangents_range hn hf) hτ hητ
    (forall_mem_range.2 hXS) (fun s hs => (hS s hs).elim fun m hm => ⟨f m, ⟨m, rfl⟩, hm⟩) hc

/-- If a set `U` deformation retracts to the image of a topological embedding `f : M → ℝᵈ`, then it
is homotopy equivalent to `M`. -/
theorem nonempty_homotopyEquiv_of_range {Z : Type*} [TopologicalSpace Z] {f : M → Z}
    (hf : IsEmbedding f) {U : Set Z} (hU : DeformsOnto U (range f)) : Nonempty (U ≃ₕ M) :=
  hU.nonempty_homotopyEquiv.map fun e => e.trans hf.toHomeomorph.symm.toHomotopyEquiv

end TopComb.HomologyInference
