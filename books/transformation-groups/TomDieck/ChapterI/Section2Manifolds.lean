module

public import TopComb.TransformationGroups.ProjectiveManifolds.GrassmannAtlas
public import TopComb.TransformationGroups.ProjectiveManifolds.HyperbolicMetric

/-!
# Chapter I, Section 2: Grassmann manifolds and the metric of hyperbolic space

The manifold structures in (2.13) of T. tom Dieck, *Transformation Groups* (pp. 16–17). The
descriptions of the same spaces as homogeneous spaces are in `Section2Homogeneous.lean`.

The Grassmann manifold `G_k(𝕜ⁿ)`, `n = k + m`, is TauCeti's `finiteGrassmannian 𝕜 k (k + m)`, for
`𝕜 = ℝ` and `𝕜 = ℂ`. Class `C^ω` over `𝕜` means real analytic for `𝕜 = ℝ` and holomorphic for
`𝕜 = ℂ`, and the statements hold for every class `C^r`. The model space of the manifold is the space
of the `k × m` matrices over `𝕜`.

The coordinates `x₁, …, xₙ, xₙ₊₁` of `ℝⁿ⁺¹` are indexed by `Fin n ⊕ Unit`, the last one by
`Sum.inr ()`. The sheet `Q` is `lorentzSheet n`, the group `O(n, 1)⁺` is `orthochronousGroup n`, and
the bilinear form of `q` is `lorentzForm`. An isometry of `Q` is a smooth diffeomorphism whose
differentials preserve the scalar products of the tangent spaces, TauCeti's `Isom`.
-/

@[expose] public section

open Bundle Matrix Module Set TauCeti TopComb Topology

open scoped Manifold ContDiff TopComb.HomogeneousExamples

namespace TomDieck

/-- **Display I.(2.13)**, the Grassmann manifolds (p. 16), for `𝕜 = ℝ` and `𝕜 = ℂ`. The space
`G_k(𝕜ⁿ)`, `n = k + m`, is a manifold over `𝕜`: a real analytic manifold for `𝕜 = ℝ` and a complex
manifold for `𝕜 = ℂ`. If `P` and `Q` are complementary subspaces of `𝕜ⁿ` with `dim P = k`, then the
map which sends a linear map `T : P → Q` to its graph `{x + T x | x ∈ P}` is an open embedding of
the vector space `Hom(P, Q)` and an analytic local diffeomorphism, and its image is the set of the
complements of `Q`. These images cover `G_k(𝕜ⁿ)`. -/
theorem display_I_2_13_grassmannManifold (𝕜 : Type*) [RCLike 𝕜] (k m : ℕ) (r : ℕ∞ω) :
    IsManifold 𝓘(𝕜, Fin k → Fin m → 𝕜) r (finiteGrassmannian 𝕜 k (k + m)) ∧
      (∀ (P Q : Submodule 𝕜 (Fin (k + m) → 𝕜)) (hPQ : IsCompl P Q) (hP : finrank 𝕜 P = k),
        (∀ (T : P →L[𝕜] Q) (v : Fin (k + m) → 𝕜),
          v ∈ (complementGraph hPQ.disjoint hP T).1 ↔ ∃ x : P, x.1 + (T x).1 = v) ∧
        IsOpenEmbedding (complementGraph (k := k) hPQ.disjoint hP) ∧
        IsLocalDiffeomorph 𝓘(𝕜, P →L[𝕜] Q) 𝓘(𝕜, Fin k → Fin m → 𝕜) r
          (complementGraph (k := k) hPQ.disjoint hP) ∧
        range (complementGraph hPQ.disjoint hP) = {V | IsCompl V.1 Q}) ∧
      ∀ V : finiteGrassmannian 𝕜 k (k + m), ∃ (P Q : Submodule 𝕜 (Fin (k + m) → 𝕜))
        (hPQ : IsCompl P Q) (hP : finrank 𝕜 P = k),
          V ∈ range (complementGraph hPQ.disjoint hP) :=
  ⟨isManifold_finiteGrassmannian r, fun _ _ hPQ hP =>
    ⟨mem_complementGraph_iff hPQ.disjoint hP, isOpenEmbedding_complementGraph hPQ hP,
      isLocalDiffeomorph_complementGraph r hPQ hP, range_complementGraph hPQ hP⟩,
    fun V => by
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl V.1
      exact ⟨V.1, Q, hQ, V.2, (range_complementGraph hQ V.2).ge hQ⟩⟩

section Action

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Display I.(2.13)**, the action on the Grassmann manifolds (p. 16), for `𝕜 = ℝ` and `𝕜 = ℂ`.
The group `GL(n, 𝕜)`, an open subset of the vector space of all `n × n` matrices, acts on
`G_k(𝕜ⁿ)` by `(A, V) ↦ A V`, and the action is real analytic for `𝕜 = ℝ` and holomorphic for
`𝕜 = ℂ`. -/
theorem display_I_2_13_grassmannAction (𝕜 : Type*) [RCLike 𝕜] (k m : ℕ) (r : ℕ∞ω) :
    (∀ (A : GL (Fin (k + m)) 𝕜) (V : finiteGrassmannian 𝕜 k (k + m)),
        (A • V).1 = V.1.map A.1.mulVecLin) ∧
      ContMDiffSMul 𝓘(𝕜, Matrix (Fin (k + m)) (Fin (k + m)) 𝕜) 𝓘(𝕜, Fin k → Fin m → 𝕜) r
        (GL (Fin (k + m)) 𝕜) (finiteGrassmannian 𝕜 k (k + m)) :=
  ⟨coe_grassmannian_gl_smul, contMDiffSMul_finiteGrassmannian r⟩

end Action

/-- **Display I.(2.13)**, the metric of hyperbolic space (p. 17). The sheet `Q` of the quadric
`q(x) = -1` is an analytic manifold of dimension `n`, and its inclusion into `ℝⁿ⁺¹` is analytic. The
differential of the inclusion identifies the tangent space of `Q` at `x` with the space of the
vectors `v` with `B(x, v) = 0`, where `B` is the bilinear form of `q`. The restriction of `B` to the
tangent spaces is positive definite, and is an analytic Riemannian metric on `Q`. -/
theorem display_I_2_13_metric (n : ℕ) :
    IsManifold (𝓡 n) ω (lorentzSheet n) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin n ⊕ Unit → ℝ) ω (Subtype.val : lorentzSheet n → _) ∧
      IsContMDiffRiemannianBundle (𝓡 n) ω (EuclideanSpace ℝ (Fin n))
        (fun x : lorentzSheet n => TangentSpace (𝓡 n) x) ∧
      ∀ x : lorentzSheet n,
        Function.Injective (mvfderiv (𝓡 n) (Subtype.val : lorentzSheet n → _) x) ∧
        range (mvfderiv (𝓡 n) (Subtype.val : lorentzSheet n → _) x) =
          {v | lorentzForm x.1 v = 0} ∧
        (∀ v, lorentzForm x.1 v = 0 → v ≠ 0 → 0 < lorentzSq v) ∧
        ∀ u v : TangentSpace (𝓡 n) x, inner ℝ u v =
          lorentzForm (mvfderiv (𝓡 n) (Subtype.val : lorentzSheet n → _) x u)
            (mvfderiv (𝓡 n) (Subtype.val : lorentzSheet n → _) x v) :=
  ⟨isManifold_lorentzSheet ω, contMDiff_coe_lorentzSheet ω,
    isContMDiffRiemannianBundle_lorentzSheet, fun x =>
      ⟨lorentzSheetTangentMap_injective x, range_lorentzSheetTangentMap x,
        fun _ hv hv0 => lorentzSq_pos_of_tangent x.2.1 hv hv0, inner_lorentzSheet x⟩⟩

/-- **Display I.(2.13)**, the isometry group of hyperbolic space (p. 17). The group `O(n, 1)⁺` is
the full isometry group of the Riemannian manifold `Q`: every matrix `A ∈ O(n, 1)⁺` gives the
isometry `x ↦ A x`, and this is an isomorphism from `O(n, 1)⁺` to the group of all isometries. -/
theorem display_I_2_13_isometryGroup (n : ℕ) :
    ∃ Φ : orthochronousGroup n ≃* TauCeti.Isom (𝓡 n) (lorentzSheet n),
      ∀ (A : orthochronousGroup n) (x : lorentzSheet n), (Φ A x).1 = A.1.1 *ᵥ x.1 :=
  ⟨orthochronousIsometryEquiv n, coe_orthochronousIsometryEquiv_apply⟩

end TomDieck
