module

public import TopComb.SemifreeCorollaries.ManifoldTwelve
public import TopComb.FiniteOrder.StandardSpheres

/-!
# Chapter VI, Section 9: semifree circle actions on spheres

Bredon, *Introduction to Compact Transformation Groups*, Corollaries VI.9.5 (p. 351) and VI.9.6
(p. 352).

Encodings:

* The sphere `S⁴ⁿ⁻¹` is the unit sphere of `ℝ⁴ⁿ` with its standard smooth structure. An infinite
  family of actions is a sequence `A : ℕ → MulAction Circle S⁴ⁿ⁻¹`. The fixed point set of `A j` is
  the image of a smooth embedding of `S⁴ᵏ⁻¹`.
* Two actions are distinct if they are not equivalent: there is no equivariant diffeomorphism. The
  statement also excludes the diffeomorphisms `φ` with `φ(c x) = c⁻¹ φ(x)`. Diffeomorphisms that
  reverse the orientation are included.
* An action is semifree if `c x = x` implies that `c = 1` or that `x` is fixed by the circle.
* The manifold of Corollary VI.9.6 is a topological space `M`. A smooth structure on it is an atlas
  of `M` with values in `ℝ¹²` with smooth changes of charts, for the given topology. An effective
  action is `FaithfulSMul`, and `TopComb.IsLocallySmooth` is the definition of p. 170.

Results:

* Corollary VI.9.5: `corollary_VI_9_5`.
* Corollary VI.9.6: `corollary_VI_9_6`.
-/

@[expose] public section

noncomputable section

open Metric Set Manifold MulAction TopComb

open scoped ContDiff Manifold

namespace CompactTransformationGroups

/-- **Corollary VI.9.5** (p. 351). For `1 < k < n` there are infinitely many distinct semifree
smooth circle actions on the sphere `S⁴ⁿ⁻¹` with the fixed point set diffeomorphic to `S⁴ᵏ⁻¹`: the
actions `A 0, A 1, …` have this property, and there is no equivariant diffeomorphism between two of
them, not even up to the automorphism `c ↦ c⁻¹` of the circle. Here `d = 4n - 1` and
`d' = 4k - 1`. -/
theorem corollary_VI_9_5 {n k d d' : ℕ} (hk : 1 < k) (hkn : k < n) (hd : d + 1 = 4 * n)
    (hd' : d' + 1 = 4 * k) :
    ∃ A : ℕ → MulAction Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      (∀ j, letI := A j
        ContMDiffSMul (𝓡 1) (𝓡 d) ∞ Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
        (∀ (c : Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), c • x = x →
          c = 1 ∨ x ∈ fixedPoints Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ∧
        (∃ (c : Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), c • x ≠ x) ∧
        ∃ i : sphere (0 : EuclideanSpace ℝ (Fin (d' + 1))) 1 →
            sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          IsSmoothEmbedding (𝓡 d') (𝓡 d) ∞ i ∧
          range i = fixedPoints Circle (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ∧
      ∀ (j l : ℕ) (φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯
          sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
        ((∀ c x, φ ((A j).smul c x) = (A l).smul c (φ x)) ∨
          ∀ c x, φ ((A j).smul c x) = (A l).smul c⁻¹ (φ x)) → j = l :=
  SemifreeCorollaries.exists_semifree_actions_on_sphere
    (SemifreeCorollaries.hasStandardIndexMultiple (by omega))
    (SemifreeCorollaries.hasStandardIndexMultiple hk) hk hkn hd hd'

/-- **Corollary VI.9.6** (p. 352). There is a closed topological manifold `M` of dimension twelve
that has a smooth structure and an effective, locally smooth, semifree circle action, and that has
no smooth structure with a non-trivial smooth circle action: for every smooth structure on `M`,
every smooth circle action on `M` is trivial. -/
theorem corollary_VI_9_6 :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : MulAction Circle M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 12)) M, IsManifold (𝓡 12) ∞ M) ∧
      ContinuousSMul Circle M ∧ FaithfulSMul Circle M ∧ IsLocallySmooth Circle M ∧
      (∀ (c : Circle) (y : M), c • y = y → c = 1 ∨ y ∈ fixedPoints Circle M) ∧
      ∀ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 12)) M) (A : MulAction Circle M),
        IsManifold (𝓡 12) ∞ M → ContMDiffSMul (𝓡 1) (𝓡 12) ∞ Circle M →
          ∀ (c : Circle) (y : M), A.smul c y = y :=
  SemifreeCorollaries.exists_manifold_without_smooth_actions
    (SemifreeCorollaries.hasStandardIndexMultiple (by norm_num))
    (SemifreeCorollaries.hasStandardIndexMultiple le_rfl)

end CompactTransformationGroups
