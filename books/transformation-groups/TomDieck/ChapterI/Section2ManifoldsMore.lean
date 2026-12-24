module

public import TopComb.TransformationGroups.ProjectiveManifolds.FlagAtlas
public import TopComb.TransformationGroups.ProjectiveManifolds.RealProjective

/-!
# Chapter I, Section 2: real projective space and flag manifolds as manifolds

The smooth structure of `ℝPⁿ` in (2.7) and the complex structure of the flag manifold `F(ℂⁿ)` in
(2.13) of T. tom Dieck, *Transformation Groups* (pp. 13–17). The descriptions of these spaces as
orbit spaces and as homogeneous spaces are in `Section2Projective.lean` and
`Section2Homogeneous.lean`.

The antipodal action of `ℤ/2` on `Sⁿ` is the action of the group `ℤˣ = {1, -1}` by signs, and `ℝPⁿ`
is its orbit space. The group `O(n + 1)` is the group of the unitary elements of the algebra of the
endomorphisms of `ℝⁿ⁺¹`, with TauCeti's structure of a Lie group.

The space `F(ℂⁿ)` of the flags is `TopComb.Geometry.Flags n`. The coordinates of its charts are the
entries `a = (a_ij)`, `i > j`, of the lower triangular matrices with diagonal entries `1`. Class
`C^r` over `ℂ` means holomorphic for `r ≥ 1`; the statements are made for every such class.
-/

@[expose] public section

open Matrix Metric Module MulAction Set TauCeti TopComb TopComb.Geometry Topology

open scoped EuclideanSpace LinearAlgebra.Projectivization Manifold ContDiff
  TopComb.HomogeneousExamples

namespace TomDieck

/-- **Display I.(2.7)**, the manifold structure of `ℝPⁿ` (p. 13). The orbit space `ℝPⁿ` of the
antipodal action of `ℤ/2 = {1, -1}` on `Sⁿ` is a compact Hausdorff space and an analytic manifold of
dimension `n`. The projection `Sⁿ → ℝPⁿ` is a covering map, with `{1, -1}` as group of deck
transformations, and an analytic local diffeomorphism. Every manifold structure `c` on `ℝPⁿ`, with
charts in `ℝⁿ`, for which the projection is a local diffeomorphism has the same maximal atlas. All
this holds in every class `C^r`. -/
theorem display_I_2_7_real_projective_manifold (n : ℕ) (r : ℕ∞ω) :
    let RP := orbitRel.Quotient ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    let π : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → RP := Quotient.mk _
    let A := IsManifold.maximalAtlas (𝓡 n) r RP
    (CompactSpace RP ∧ T2Space RP ∧ IsManifold (𝓡 n) r RP) ∧
      IsQuotientCoveringMap π ℤˣ ∧ IsLocalDiffeomorph (𝓡 n) (𝓡 n) r π ∧
      ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) RP,
        (letI := c; IsManifold (𝓡 n) r RP) → (letI := c; IsLocalDiffeomorph (𝓡 n) (𝓡 n) r π) →
          (letI := c; IsManifold.maximalAtlas (𝓡 n) r RP) = A :=
  have h := isManifold_antipodalOrbitSpace (n := n) (EuclideanSpace ℝ (Fin (n + 1))) r
  ⟨⟨inferInstance, inferInstance, h.1⟩, h.2.1, h.2.2, maximalAtlas_antipodalOrbitSpace_unique r⟩

/-- **Display I.(2.7)**, `ℝPⁿ` as the manifold of lines (p. 13). The orbit space `ℝPⁿ = Sⁿ/{1, -1}`
is diffeomorphic to the manifold `P(ℝⁿ⁺¹)` of the one-dimensional subspaces of `ℝⁿ⁺¹`, whose charts
are the quotients of the homogeneous coordinates: the orbit of `x` corresponds to the line spanned
by `x`. The diffeomorphism and its inverse are analytic. -/
theorem display_I_2_7_real_projective_lines (n : ℕ) :
    ∃ Φ : Diffeomorph (𝓡 n) 𝓘(ℝ, Fin n → ℝ)
        (orbitRel.Quotient ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
        (ℙ ℝ (Fin (n + 1) → ℝ)) ω,
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (Φ (Quotient.mk _ x)).submodule = Submodule.span ℝ {x.1.ofLp} :=
  ⟨antipodalOrbitSpaceDiffeomorph n, fun x => by
    rw [antipodalOrbitSpaceDiffeomorph_mk, Projectivization.submodule_mk]⟩

/-- **Display I.(2.7)**, the orthogonal group and `ℝPⁿ` (p. 13). The Lie group `O(n + 1)` of the
linear maps `A` of `ℝⁿ⁺¹` with `‖A x‖ = ‖x‖` for all `x` acts smoothly on `Sⁿ` by `A x`, and it acts
smoothly on `ℝPⁿ` by `A [x] = [A x]`. -/
theorem display_I_2_7_real_projective_action (n : ℕ) :
    letI := orthogonalSphereMulAction (EuclideanSpace ℝ (Fin (n + 1)))
    haveI := smulCommClass_orthogonal_antipodal (EuclideanSpace ℝ (Fin (n + 1)))
    letI := orbitSpaceMulAction
      (unitary (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) ℤˣ
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (∀ A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        A ∈ unitary (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) ↔
          ∀ x, ‖A x‖ = ‖x‖) ∧
      (∀ (A : unitary (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
        (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
          (A • x).1 = A.1 x.1 ∧
          A • (Quotient.mk _ x :
              orbitRel.Quotient ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =
            Quotient.mk _ (A • x)) ∧
      ContMDiffSMul (Unitary.model (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)))) (𝓡 n) ∞
        (unitary (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ContMDiffSMul (Unitary.model (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)))) (𝓡 n) ∞
        (unitary (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
        (orbitRel.Quotient ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  ⟨mem_unitary_iff_forall_norm_map _, fun _ _ => ⟨rfl, rfl⟩,
    contMDiffSMul_orthogonalSphere _, contMDiffSMul_antipodalOrbitSpace _⟩

/-- **Display I.(2.13)**, the flag manifold as a complex manifold (p. 17). The space `F(ℂⁿ)` of the
flags of `ℂⁿ` is a complex manifold of dimension `n (n - 1)/2`. For `g ∈ GL(n, ℂ)` let `φ_g` send a
family `a = (a_ij)`, `i > j`, of complex numbers to the image of the flag `[e₁], [e₁, e₂], …` under
`g L`, where `L` is the lower triangular matrix with diagonal entries `1` and the entries `a` below
the diagonal. The maps `φ_g` are open embeddings, their images cover `F(ℂⁿ)`, and their inverses
are charts of the complex manifold. -/
theorem display_I_2_13_flagManifold (n : ℕ) (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (Flags n) ∧
      finrank ℂ ({p : Fin n × Fin n // p.2 < p.1} → ℂ) = n * (n - 1) / 2 ∧
      (∀ (a : {p : Fin n × Fin n // p.2 < p.1} → ℂ) (i j : Fin n),
        (lowerUnitriangularGL a).1 i j =
          if h : j < i then a ⟨(i, j), h⟩ else (1 : Matrix (Fin n) (Fin n) ℂ) i j) ∧
      (∀ (g : GL (Fin n) ℂ) (a : {p : Fin n × Fin n // p.2 < p.1} → ℂ),
        flagCell g a = (g * lowerUnitriangularGL a) • standardFlag n) ∧
      (∀ g : GL (Fin n) ℂ, IsOpenEmbedding (flagCell g) ∧
        ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ) r (Flags n),
          e.source = range (flagCell g) ∧ ∀ a, e (flagCell g a) = a) ∧
      ∀ F : Flags n, ∃ g : GL (Fin n) ℂ, F ∈ range (flagCell g) :=
  ⟨isManifold_flags r, finrank_flagCoordinates n, fun _ _ _ => rfl, fun _ _ => rfl,
    fun g => ⟨isOpenEmbedding_flagCell g, flagChart g, flagChart_mem_maximalAtlas r g,
      flagChart_source g, flagChart_flagCell g⟩, exists_mem_range_flagCell⟩

section Action

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Display I.(2.13)**, `F(ℂⁿ) ≅ GL(n, ℂ)/B` as a coset space of a complex Lie group (p. 17). The
group `GL(n, ℂ)` is an open subset of the vector space of all `n × n` matrices, and `B` is the
subgroup of the upper triangular matrices. The map `GL(n, ℂ) → F(ℂⁿ)` which sends `A` to the image
of the flag `[e₁], [e₁, e₂], …` under `A` has the cosets `A B` as fibres and is a surjective
holomorphic submersion, and the action of `GL(n, ℂ)` on `F(ℂⁿ)` is holomorphic. Every structure `c`
of a complex manifold on `F(ℂⁿ)`, with the same model space, for which this map is a holomorphic
submersion has the same maximal atlas. -/
theorem display_I_2_13_flagAction (n : ℕ) {r : ℕ∞ω} (hr : 1 ≤ r) :
    let π : GL (Fin n) ℂ → Flags n := fun A => A • standardFlag n
    let I := 𝓘(ℂ, {p : Fin n × Fin n // p.2 < p.1} → ℂ)
    let 𝒜 := IsManifold.maximalAtlas I r (Flags n)
    (∀ A A' : GL (Fin n) ℂ, π A = π A' ↔ A⁻¹ * A' ∈ upperTriangularGroup (Fin n) ℂ) ∧
      Function.Surjective π ∧
      Manifold.IsSubmersion 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) I r π ∧
      ContMDiffSMul 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) I r (GL (Fin n) ℂ) (Flags n) ∧
      ∀ c : ChartedSpace ({p : Fin n × Fin n // p.2 < p.1} → ℂ) (Flags n),
        (letI := c; IsManifold I r (Flags n)) →
        (letI := c; Manifold.IsSubmersion 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) I r π) →
          (letI := c; IsManifold.maximalAtlas I r (Flags n)) = 𝒜 :=
  ⟨fun A A' => by
      rw [← stabilizer_standardFlag, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact eq_comm,
    exists_smul_eq (GL (Fin n) ℂ) (standardFlag n), isSubmersion_smul_standardFlag hr,
    contMDiffSMul_flags r, maximalAtlas_flags_unique hr⟩

end Action

end TomDieck
