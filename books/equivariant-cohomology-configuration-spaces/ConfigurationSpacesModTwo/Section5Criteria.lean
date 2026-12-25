module

public import ConfigurationSpacesModTwo.Basic
public import TopComb.RegularMaps.Complex

/-!
# The criteria for regular and skew embeddings (Sections 5.1–5.3)

Lemmas 5.2, 5.4, 5.16 and 5.20 of arXiv:2004.12350: a regular or skew embedding `ℝ^d → ℝ^N` makes
dual Stiefel–Whitney classes of the bundles `ξ_{ℝ^d,k}` vanish.

The definitions are in the library: `TopComb.RegularMaps.IsRegular` (Definition 5.1),
`IsSkewEmbedding` (Definition 5.15), `IsRegularSkewEmbedding` (Definition 5.19),
`IsComplexRegular` (Definition 5.23) and `IsComplexSkewEmbedding` (Definition 5.24), for maps
between normed spaces; a smooth embedding is a smooth topological embedding with injective
differentials. The three lemmas on dual classes are proved for the larger classes `IsSkew` and
`IsRegularSkew` of continuously differentiable maps that satisfy the condition of independence.
-/

public section

noncomputable section

open Module TopComb TopComb.RegularMaps TopComb.ProjectionBundle TopComb.Configuration
open TopComb.Geometry (Vec)
open TopComb.Height (cls_injective)

namespace ConfigurationSpacesModTwo

/-- **Lemma 5.2.** A `k`-regular map `f : X → ℝ^N` gives a map from the space of ordered
configurations of `k` points of `X` to the space of `k`-frames of `ℝ^N` that commutes with the
permutations of the points and of the vectors. Here `X` is any topological space, and a map is
`k`-regular if it is continuous and takes `k` distinct points to linearly independent vectors. -/
theorem lemma_5_2 {X : Type} [TopologicalSpace X] {N k : ℕ} {f : X → EuclideanSpace ℝ (Fin N)}
    (hc : Continuous f)
    (hf : ∀ x : Fin k → X, Function.Injective x → LinearIndependent ℝ (f ∘ x)) :
    ∃ F : C({x : Fin k → X // Function.Injective x},
        {y : Fin k → EuclideanSpace ℝ (Fin N) // LinearIndependent ℝ y}),
      ∀ (σ : Equiv.Perm (Fin k)) (x y : {x : Fin k → X // Function.Injective x}),
        y.1 = x.1 ∘ σ → (F y).1 = (F x).1 ∘ σ := by
  refine ⟨⟨fun x ↦ ⟨f ∘ x.1, hf x.1 x.2⟩, ?_⟩, fun σ x y h ↦ ?_⟩
  · exact (continuous_pi fun i ↦ hc.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  · change f ∘ y.1 = _
    rw [h]
    rfl

/-- The values of a function at the points of a configuration, moved into a ball: every continuous
`g : ℝ^d → W` gives linear maps `v ↦ ∑ vᵢ g(c + r σ(pᵢ))` on the fibres of `ξ_{ℝ^d,k}`, where `σ` is
the homeomorphism of `ℝ^d` with the open unit ball. -/
theorem hasPointMaps_configurationBundle (d k : ℕ) :
    (configurationBundle d k).HasPointMaps (Vec d) k := fun W _ _ g ↦ by
  have hg := isRegular_monomialMap d k
  let φ : C((Vec d × ℝ) × Vec d, W) :=
    ⟨fun z ↦ g (z.1.1 + z.1.2 • Configuration.ballMap d z.2), by fun_prop⟩
  refine ⟨evalMap hg φ, fun c r x hr ↦ ?_⟩
  obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d k).surjective x
  refine ⟨fun i ↦ c + r • Configuration.ballMap d (p.1 i),
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap ∘ₗ
    (coefficients hg p).toLinearMap, fun i j h ↦ ?_, fun i ↦ ?_, fun v hv h ↦ ?_, fun v hv ↦ ?_⟩
  · exact p.2 (Configuration.ballMap_injective (smul_right_injective _ hr.ne' (add_left_cancel h)))
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [Configuration.norm_ballMap_lt (p.1 i)]
  · obtain ⟨u, rfl⟩ := (fiber_regularBundle hg p).le hv
    have h1 : coefficients hg p (regularOp hg p u) = 0 :=
      (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).injective (h.trans (map_zero _).symm)
    rw [coefficients_regularOp] at h1
    exact (congrArg (regularOp hg p) h1).trans (map_zero _)
  · exact (evalMap_proj hg φ (c, r) p v).trans (combination_apply φ (c, r) p _)

/-- A nonzero dual class of `ξ_{ℝ^d,k}^{⊕c}` of degree `i`. -/
theorem hasDualBundle_of_ne_zero {d k c i : ℕ} (hd : 1 ≤ d)
    (h : ((hasRank_configurationBundle d k).copies c).dualSW i ≠ 0) :
    HasDualBundle (Vec d) c k i := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Infinite (Vec d) := Module.Free.infinite ℝ (Vec d)
  have : Nonempty (Geometry.UnorderedEuclidean d k) :=
    ⟨proj d k ⟨fun i ↦ Infinite.natEmbedding (Vec d) i,
      (Infinite.natEmbedding (Vec d)).injective.comp Fin.val_injective⟩⟩
  exact ⟨_, _, inferInstance, this, inferInstance, inferInstance, inferInstance, _,
    hasRank_configurationBundle d k, hasPointMaps_configurationBundle d k, i, le_rfl, h⟩

/-- **Lemma 5.4.** Let `d ≥ 1`. If the dual Stiefel–Whitney class `w̄_{N-k+1}(ξ_{ℝ^d,k})` does not
vanish, then there is no `k`-regular map `ℝ^d → ℝ^N`. -/
theorem lemma_5_4 {d k N : ℕ} (hd : 1 ≤ d) (h : dualXi d k (N + 1 - k) ≠ 0) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f := by
  rintro ⟨f, hf⟩
  have h1 : HasDualBundle (Vec d) 1 k (N + 1 - k) :=
    hasDualBundle_of_ne_zero hd (by rwa [HasRank.dualSW_copies_one])
  have h1 := h1.le_finrank_of_isRegular hf
  rw [finrank_euclideanSpace_fin] at h1
  omega

/-- A nonzero dual class of an external sum has a nonzero component. -/
theorem exists_dualSW_ne_zero_of_prodSum {X Y V V' : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {E : ProjectionBundle X V} {E' : ProjectionBundle Y V'} {r s i : ℕ} (hr : E.HasRank r)
    (hs : E'.HasRank s) (h : (hr.prodSum hs).dualSW i ≠ 0) :
    ∃ a b, a + b = i ∧ hr.dualSW a ≠ 0 ∧ hs.dualSW b ≠ 0 := by
  by_contra! h0
  refine h (cls_injective i ?_)
  rw [← HasRank.coeff_dualSeries, hr.dualSeries_prodSum hs, PowerSeries.coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, HasRank.coeff_dualSeries,
    HasRank.coeff_dualSeries]
  by_cases ha : hr.dualSW p.1 = 0
  · rw [ha, map_zero, map_zero, zero_mul]
  · rw [h0 p.1 p.2 (Finset.mem_antidiagonal.1 hp) ha, map_zero, map_zero, mul_zero]

/-- **Lemma 5.20**, for continuously differentiable maps. Let `d ≥ 1`. If the dual Stiefel–Whitney
class `w̄_{N-(d+1)l-k+2}(ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)})` does not vanish, then there is no
`k`-regular-`l`-skew map `ℝ^d → ℝ^N`. -/
theorem lemma_5_20_contDiff {d k l N : ℕ} (hd : 1 ≤ d)
    (h : dualXiProduct d k l (N + 2 - (d + 1) * l - k) ≠ 0) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f := by
  rintro ⟨f, hf⟩
  obtain ⟨a, b, hab, ha, hb⟩ := exists_dualSW_ne_zero_of_prodSum
    (hasRank_configurationBundle d k) ((hasRank_configurationBundle d l).copies (d + 1)) h
  have h1 : HasDualBundle (Vec d) 1 k a :=
    hasDualBundle_of_ne_zero hd (by rw [HasRank.dualSW_copies_one]; exact ha)
  have h2 : HasDualBundle (Vec d) (d + 1) l b := hasDualBundle_of_ne_zero hd hb
  have h1 := h1.le_finrank_of_isRegularSkew hd h2 hf
  rw [finrank_euclideanSpace_fin] at h1
  omega

/-- **Lemma 5.20.** Let `d, k, l ≥ 1`. If the dual Stiefel–Whitney class
`w̄_{N-(d+1)l-k+2}(ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)})` does not vanish, then there is no
`k`-regular-`l`-skew embedding `ℝ^d → ℝ^N`. -/
theorem lemma_5_20 {d k l N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h : dualXiProduct d k l (N + 2 - (d + 1) * l - k) ≠ 0) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  fun ⟨f, hf⟩ ↦ lemma_5_20_contDiff hd h ⟨f, hf.isRegularSkew (by omega)⟩

/-- **Lemma 5.16**, for continuously differentiable maps. Let `d ≥ 1`. If the dual Stiefel–Whitney
class `w̄_{N-(d+1)l+2}(ξ_{ℝ^d,l}^{⊕(d+1)})` does not vanish, then there is no `l`-skew map
`ℝ^d → ℝ^N`. -/
theorem lemma_5_16_contDiff {d l N : ℕ} (hd : 1 ≤ d)
    (h : dualXiMultiple d l (N + 2 - (d + 1) * l) ≠ 0) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkew l f := by
  rintro ⟨f, hf⟩
  have h1 := (hasDualBundle_zero (Vec d) 1).le_finrank_of_isRegularSkew hd
    (hasDualBundle_of_ne_zero hd h) (isRegularSkew_zero_iff.2 hf)
  rw [finrank_euclideanSpace_fin] at h1
  omega

/-- **Lemma 5.16.** Let `d, l ≥ 1`. If the dual Stiefel–Whitney class
`w̄_{N-(d+1)l+2}(ξ_{ℝ^d,l}^{⊕(d+1)})` does not vanish, then there is no `l`-skew embedding
`ℝ^d → ℝ^N`. -/
theorem lemma_5_16 {d l N : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (h : dualXiMultiple d l (N + 2 - (d + 1) * l) ≠ 0) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkewEmbedding l f :=
  fun ⟨f, hf⟩ ↦ lemma_5_16_contDiff hd h ⟨f, hf.isSkew hl⟩

end ConfigurationSpacesModTwo
