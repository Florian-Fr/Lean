module

public import TopComb.TransformationGroups.HomogeneousExamples.Flags
public import TopComb.TransformationGroups.HomogeneousExamples.HyperbolicQuadric
public import TauCeti.Analysis.Matrix.UnitaryGroup.MaximalTorus
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Chapter I, Section 2: homogeneous spaces

The examples of (2.13) of T. tom Dieck, *Transformation Groups* (pp. 16–17): spheres in complex
space, Stiefel manifolds, Grassmann manifolds, flag manifolds and hyperbolic space as homogeneous
spaces. Every isomorphism `G/H ≅ X` is an isomorphism of `G`-spaces, `TopComb`'s
`EquivariantHomeomorph`, and the subgroups `H` are the groups of block matrices of the text. The
Stiefel manifold `V_k(𝕜ⁿ)` and the Grassmann manifold `G_k(𝕜ⁿ)` are TauCeti's
`finiteOrthonormalFrame 𝕜 k n` and `finiteGrassmannian 𝕜 k n`, and the flag manifold `F(ℂⁿ)` is
`TopComb.Geometry.Flags n`. The number `n - k` of the text is called `m` here, so `n = k + m`. The
real spheres are in `Section2.lean`.

For hyperbolic space the coordinates `x₁, …, xₙ, xₙ₊₁` of `ℝⁿ⁺¹` are indexed by `Fin n ⊕ Unit`, the
last one by `Sum.inr ()`. The groups `O(n, 1)`, `SO(n, 1)`, `O(n, 1)⁺` and `SO(n, 1)⁺` are the
subgroups `lorentzGroup n`, `specialLorentzGroup n`, `orthochronousGroup n` and
`properLorentzGroup n` of `GL(n + 1, ℝ)`. The Riemannian metric induced by the form `q`, the
isometry group of the resulting Riemannian manifold, and the manifold structure of the Grassmann
manifolds are in `Section2Manifolds.lean`.
-/

@[expose] public section

open MulAction Matrix TauCeti TopComb TopComb.Geometry

open scoped TopComb.HomogeneousExamples MatrixGroups

namespace TomDieck

/-- **Display I.(2.13)**, complex spheres (p. 16). The unitary group `U(n)`, `n = 1 + m`, acts on
the unit sphere of `ℂⁿ`, a sphere of dimension `2 n - 1`; the action is transitive, the isotropy
group of the first unit vector is the group of the matrices `1 ⊕ B` with `B ∈ U(m)`, isomorphic to
`U(m)`, and `A ↦ A e₁` induces an isomorphism of `U(n)`-spaces `U(n)/U(n - 1) ≅ S^(2 n - 1)`. -/
theorem display_I_2_13_complexSphere (m : ℕ) :
    letI := unitarySphereMulAction ℂ (1 + m)
    IsPretransitive (unitaryGroup (Fin (1 + m)) ℂ)
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin (1 + m))) 1) ∧
      stabilizer (unitaryGroup (Fin (1 + m)) ℂ) (unitarySphereBasePoint ℂ m) =
        (UnitaryGroup.fromBlocksOne ℂ 1 m).range ∧
      Nonempty (unitaryGroup (Fin m) ℂ ≃ₜ* (UnitaryGroup.fromBlocksOne ℂ 1 m).range) ∧
      ∃ Φ : EquivariantHomeomorph (unitaryGroup (Fin (1 + m)) ℂ)
          (unitaryGroup (Fin (1 + m)) ℂ ⧸ (UnitaryGroup.fromBlocksOne ℂ 1 m).range)
          (Metric.sphere (0 : EuclideanSpace ℂ (Fin (1 + m))) 1),
        ∀ A : unitaryGroup (Fin (1 + m)) ℂ,
          Φ (A : unitaryGroup (Fin (1 + m)) ℂ ⧸ _) = A • unitarySphereBasePoint ℂ m :=
  letI := unitarySphereMulAction ℂ (1 + m)
  ⟨isPretransitive_unitarySphere ℂ m, stabilizer_unitarySphereBasePoint ℂ m,
    ⟨fromBlocksOneEquivRange ℂ 1 m⟩, unitarySphereEquivariantHomeomorph ℂ m,
    unitarySphereEquivariantHomeomorph_mk ℂ m⟩

/-- **Display I.(2.13)**, Stiefel manifolds (p. 16), for `𝕜 = ℝ` and, as remarked in the text for
the following examples, for `𝕜 = ℂ`; `U(n)` is `O(n)` when `𝕜 = ℝ`. The group `U(n)`, `n = k + m`,
acts transitively on the orthonormal `k`-frames of `𝕜ⁿ` by `A (x₁, …, x_k) = (A x₁, …, A x_k)`, the
isotropy group of `(e₁, …, e_k)` is the group of the matrices `1 ⊕ B`, isomorphic to `U(n - k)`, and
`V_k(𝕜ⁿ) ≅ U(n)/U(n - k)` as `U(n)`-spaces. -/
theorem display_I_2_13_stiefel (𝕜 : Type*) [RCLike 𝕜] (k m : ℕ) :
    letI := finiteOrthonormalFrame.unitaryMulAction 𝕜 k (k + m)
    (∀ (A : unitaryGroup (Fin (k + m)) 𝕜) (x : finiteOrthonormalFrame 𝕜 k (k + m)) (i : Fin k),
        (A • x).1 i = A.1 *ᵥ x.1 i) ∧
      IsPretransitive (unitaryGroup (Fin (k + m)) 𝕜) (finiteOrthonormalFrame 𝕜 k (k + m)) ∧
      stabilizer (unitaryGroup (Fin (k + m)) 𝕜)
          (finiteOrthonormalFrame.standard 𝕜 (Nat.le_add_right k m)) =
        (UnitaryGroup.fromBlocksOne 𝕜 k m).range ∧
      Nonempty (unitaryGroup (Fin m) 𝕜 ≃ₜ* (UnitaryGroup.fromBlocksOne 𝕜 k m).range) ∧
      ∃ Φ : EquivariantHomeomorph (unitaryGroup (Fin (k + m)) 𝕜)
          (unitaryGroup (Fin (k + m)) 𝕜 ⧸ (UnitaryGroup.fromBlocksOne 𝕜 k m).range)
          (finiteOrthonormalFrame 𝕜 k (k + m)),
        ∀ A : unitaryGroup (Fin (k + m)) 𝕜, Φ (A : unitaryGroup (Fin (k + m)) 𝕜 ⧸ _) =
          A • finiteOrthonormalFrame.standard 𝕜 (Nat.le_add_right k m) :=
  letI := finiteOrthonormalFrame.unitaryMulAction 𝕜 k (k + m)
  ⟨fun A x i => congrFun (finiteOrthonormalFrame.coe_unitaryMap A x) i,
    .of_orbit (finiteOrthonormalFrame.unitaryMap_standard_surjective (Nat.le_add_right k m)),
    stabilizer_standardFrame 𝕜 k m, ⟨fromBlocksOneEquivRange 𝕜 k m⟩,
    stiefelEquivariantHomeomorph 𝕜 k m, stiefelEquivariantHomeomorph_mk 𝕜 k m⟩

/-- **Display I.(2.13)**, Grassmann manifolds (p. 16), for `𝕜 = ℝ` and `𝕜 = ℂ` together; `U(n)` is
`O(n)` when `𝕜 = ℝ`. The group `U(n)`, `n = k + m`, acts transitively on the `k`-dimensional
subspaces of `𝕜ⁿ`, the isotropy group of `[e₁, …, e_k]` is the group of the block matrices `A ⊕ B`
with `A ∈ U(k)` and `B ∈ U(n - k)`, isomorphic to `U(k) × U(n - k)`, and
`G_k(𝕜ⁿ) ≅ U(n)/(U(k) × U(n - k))` as `U(n)`-spaces. -/
theorem display_I_2_13_grassmann (𝕜 : Type*) [RCLike 𝕜] (k m : ℕ) :
    (∀ (A : unitaryGroup (Fin (k + m)) 𝕜) (V : finiteGrassmannian 𝕜 k (k + m)),
        (A • V).1 = V.1.map A.1.mulVecLin) ∧
      IsPretransitive (unitaryGroup (Fin (k + m)) 𝕜) (finiteGrassmannian 𝕜 k (k + m)) ∧
      stabilizer (unitaryGroup (Fin (k + m)) 𝕜) (standardPlane 𝕜 (Nat.le_add_right k m)) =
        (unitaryBlockSum 𝕜 k m).range ∧
      Nonempty (unitaryGroup (Fin k) 𝕜 × unitaryGroup (Fin m) 𝕜 ≃ₜ*
        (unitaryBlockSum 𝕜 k m).range) ∧
      ∃ Φ : EquivariantHomeomorph (unitaryGroup (Fin (k + m)) 𝕜)
          (unitaryGroup (Fin (k + m)) 𝕜 ⧸ (unitaryBlockSum 𝕜 k m).range)
          (finiteGrassmannian 𝕜 k (k + m)),
        ∀ A : unitaryGroup (Fin (k + m)) 𝕜, Φ (A : unitaryGroup (Fin (k + m)) 𝕜 ⧸ _) =
          A • standardPlane 𝕜 (Nat.le_add_right k m) :=
  ⟨coe_grassmannian_unitary_smul, inferInstance, stabilizer_standardPlane k m,
    ⟨unitaryBlockSumEquivRange 𝕜 k m⟩, grassmannianEquivariantHomeomorph 𝕜 k m,
    grassmannianEquivariantHomeomorph_mk k m⟩

/-- **Display I.(2.13)**, flag manifolds (pp. 16–17). The unitary group `U(n)` acts transitively on
the complete flags of `ℂⁿ`; the isotropy group of the flag `[e₁], [e₁, e₂], …` is the group `T(n)`
of diagonal matrices, a maximal torus of `U(n)`; and `F(ℂⁿ) ≅ U(n)/T(n)` as `U(n)`-spaces. -/
theorem display_I_2_13_flags (n : ℕ) :
    IsPretransitive (unitaryGroup (Fin n) ℂ) (Flags n) ∧
      stabilizer (unitaryGroup (Fin n) ℂ) (standardFlag n) = unitaryTorus (Fin n) ∧
      (∀ A : unitaryGroup (Fin n) ℂ, A ∈ unitaryTorus (Fin n) ↔ A.1.IsDiag) ∧
      Lie.IsMaximalTorus (unitaryTorus (Fin n)) ∧
      ∃ Φ : EquivariantHomeomorph (unitaryGroup (Fin n) ℂ)
          (unitaryGroup (Fin n) ℂ ⧸ unitaryTorus (Fin n)) (Flags n),
        ∀ A : unitaryGroup (Fin n) ℂ, Φ (A : unitaryGroup (Fin n) ℂ ⧸ _) = A • standardFlag n :=
  ⟨inferInstance, stabilizer_unitary_standardFlag, fun _ => mem_unitaryTorus_iff,
    isMaximalTorus_unitaryTorus, flagsUnitaryEquivariantHomeomorph n,
    flagsUnitaryEquivariantHomeomorph_mk⟩

/-- **Display I.(2.13)**, flag manifolds (p. 17). The group `GL(n, ℂ)` acts transitively on the
complete flags of `ℂⁿ`; the isotropy group of the flag `[e₁], [e₁, e₂], …` is the group `B` of upper
triangular matrices; and `F(ℂⁿ) ≅ GL(n, ℂ)/B` as `GL(n, ℂ)`-spaces. -/
theorem display_I_2_13_flags_gl (n : ℕ) :
    IsPretransitive (GL (Fin n) ℂ) (Flags n) ∧
      stabilizer (GL (Fin n) ℂ) (standardFlag n) = upperTriangularGroup (Fin n) ℂ ∧
      (∀ A : GL (Fin n) ℂ, A ∈ upperTriangularGroup (Fin n) ℂ ↔ ∀ i j, j < i → A.1 i j = 0) ∧
      ∃ Φ : EquivariantHomeomorph (GL (Fin n) ℂ)
          (GL (Fin n) ℂ ⧸ upperTriangularGroup (Fin n) ℂ) (Flags n),
        ∀ A : GL (Fin n) ℂ, Φ (A : GL (Fin n) ℂ ⧸ _) = A • standardFlag n :=
  ⟨inferInstance, stabilizer_standardFlag,
    fun _ => UpperTriangularGroup.mem_iff.trans
      ⟨fun h _ _ hij => h hij, fun h _ _ hij => h _ _ hij⟩,
    flagsGLEquivariantHomeomorph n, flagsGLEquivariantHomeomorph_mk⟩

/-- **Display I.(2.13)**, the quadric (p. 17). Let `q(x) = x₁² + ⋯ + xₙ² - xₙ₊₁²` on `ℝⁿ⁺¹`,
`M = {q = -1}` and `Q = {q = -1, xₙ₊₁ ≥ 1}`. The derivative of `q` at `x` in the direction `v` is
`2 B(x, v)`, with `B` the bilinear form of `q`; the form `q` is positive definite on the space of
the vectors `v` tangent to `Q` at `x ∈ Q`, that is, of the `v` with `B(x, v) = 0`. The group
`O(n, 1)` of the matrices leaving `q` invariant acts transitively on `M`, and `M` has two
components, one of which is `Q`. -/
theorem display_I_2_13_quadric (n : ℕ) :
    (∀ x : Fin n ⊕ Unit → ℝ, lorentzSq x = ∑ i, x (.inl i) ^ 2 - x (.inr ()) ^ 2) ∧
      (∀ x v : Fin n ⊕ Unit → ℝ,
        HasDerivAt (fun s : ℝ => lorentzSq (x + s • v)) (2 * lorentzForm x v) 0) ∧
      (∀ x ∈ lorentzSheet n, ∀ v, lorentzForm x v = 0 → v ≠ 0 → 0 < lorentzSq v) ∧
      (∀ A : GL (Fin n ⊕ Unit) ℝ,
        A ∈ lorentzGroup n ↔ ∀ x, lorentzSq (A.1 *ᵥ x) = lorentzSq x) ∧
      IsPretransitive (lorentzGroup n) (lorentzQuadric n) ∧
      Nat.card (ConnectedComponents (lorentzQuadric n)) = 2 ∧
      ∃ x : lorentzQuadric n, connectedComponent x = {y | y.1 ∈ lorentzSheet n} :=
  ⟨fun _ => rfl, hasDerivAt_lorentzSq, fun _ hx _ hv h0 => lorentzSq_pos_of_tangent hx.1 hv h0,
    fun _ => Iff.rfl, isPretransitive_lorentzQuadric, card_connectedComponents_lorentzQuadric,
    _, connectedComponent_lorentzQuadric⟩

/-- **Display I.(2.13)**, the groups (p. 17). For `n ≥ 1` the group `O(n, 1)` has four components
and `SO(n, 1)` has two. The matrices `(aᵢⱼ) ∈ O(n, 1)` with `aₙ₊₁,ₙ₊₁ > 0` form the subgroup
`O(n, 1)⁺`; it consists of the elements of `O(n, 1)` which leave `Q` invariant. The group
`SO(n, 1)⁺ = SO(n, 1) ∩ O(n, 1)⁺` is the component of the identity of `O(n, 1)`. -/
theorem display_I_2_13_lorentz (n : ℕ) [NeZero n] :
    Nat.card (ConnectedComponents (lorentzGroup n)) = 4 ∧
      Nat.card (ConnectedComponents (specialLorentzGroup n)) = 2 ∧
      (∀ A : GL (Fin n ⊕ Unit) ℝ, A ∈ orthochronousGroup n ↔
        A ∈ lorentzGroup n ∧ 0 < A.1 (.inr ()) (.inr ())) ∧
      (∀ A ∈ lorentzGroup n,
        A ∈ orthochronousGroup n ↔ ∀ x ∈ lorentzSheet n, A.1 *ᵥ x ∈ lorentzSheet n) ∧
      properLorentzGroup n = specialLorentzGroup n ⊓ orthochronousGroup n ∧
      connectedComponent (1 : lorentzGroup n) = {A | A.1 ∈ properLorentzGroup n} :=
  ⟨card_connectedComponents_lorentzGroup, card_connectedComponents_specialLorentzGroup,
    fun _ => Iff.rfl, fun _ => mem_orthochronousGroup_iff, rfl,
    connectedComponent_one_lorentzGroup⟩

/-- **Display I.(2.13)**, hyperbolic space as a homogeneous space (p. 17). The group
`G(n) = SO(n, 1)⁺` acts transitively on `Q`, the isotropy group of `(0, …, 0, 1)` is the group of
the matrices `B ⊕ 1` with `B ∈ SO(n)`, isomorphic to `SO(n)`, and `Q ≅ G(n)/SO(n)` as `G(n)`-spaces.
-/
theorem display_I_2_13_hyperbolic (n : ℕ) :
    IsPretransitive (properLorentzGroup n) (lorentzSheet n) ∧
      stabilizer (properLorentzGroup n)
          (⟨lorentzBasePoint n, lorentzBasePoint_mem_sheet⟩ : lorentzSheet n) =
        (rotationToLorentz n).range ∧
      Nonempty (specialOrthogonalGroup (Fin n) ℝ ≃ₜ* (rotationToLorentz n).range) ∧
      ∃ Φ : EquivariantHomeomorph (properLorentzGroup n)
          (properLorentzGroup n ⧸ (rotationToLorentz n).range) (lorentzSheet n),
        ∀ A : properLorentzGroup n, (Φ (A : properLorentzGroup n ⧸ _)).1 =
          A.1.1 *ᵥ lorentzBasePoint n :=
  ⟨isPretransitive_lorentzSheet, stabilizer_lorentzBasePoint, ⟨rotationEquivRange n⟩,
    lorentzSheetEquivariantHomeomorph n,
    fun A => congrArg Subtype.val (lorentzSheetEquivariantHomeomorph_mk A)⟩

/-- **Display I.(2.13)**, the upper half plane (p. 17). The group `SL(2, ℝ)` acts on the upper half
plane `ℍ` by `z ↦ (a z + b)/(c z + d)`, the isotropy group of `i` is `SO(2)`, and
`ℍ ≅ SL(2, ℝ)/SO(2)` as `SL(2, ℝ)`-spaces. -/
theorem display_I_2_13_upperHalfPlane :
    (∀ (A : SL(2, ℝ)) (z : UpperHalfPlane),
        ((A • z : UpperHalfPlane) : ℂ) = (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)) ∧
      (∀ A : SL(2, ℝ), A ∈ stabilizer SL(2, ℝ) UpperHalfPlane.I ↔
        A.1 ∈ specialOrthogonalGroup (Fin 2) ℝ) ∧
      ∃ Φ : EquivariantHomeomorph SL(2, ℝ)
          (SL(2, ℝ) ⧸ specialOrthogonalSubgroupTwo) UpperHalfPlane,
        ∀ A : SL(2, ℝ), Φ (A : SL(2, ℝ) ⧸ _) = A • UpperHalfPlane.I :=
  ⟨fun A z => by simpa using UpperHalfPlane.coe_specialLinearGroup_apply A z,
    fun A => by rw [stabilizer_upperHalfPlane_I, mem_specialOrthogonalSubgroupTwo_iff],
    upperHalfPlaneEquivariantHomeomorph, upperHalfPlaneEquivariantHomeomorph_mk⟩

end TomDieck
