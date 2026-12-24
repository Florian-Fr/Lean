module

public import TopComb.LieGroups.AbelianSplitting.IrreducibleRepresentations
public import TopComb.TransformationGroups.HomogeneousExamples.ProjectiveFixedPoints
public import TopComb.TransformationGroups.HomogeneousExamples.ProjectiveOrbitSpaces
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace

/-!
# Chapter I, Section 2: projective spaces

The projective spaces as orbit spaces of free actions in (2.7), and the action of a group on the
projective space of a representation in (2.8), of T. tom Dieck, *Transformation Groups*, Chapter I,
Section 2 (pp. 13–14). The projective space `P(V)` of the lines in `V` is Mathlib's
`ℙ ℂ V = Projectivization ℂ V` with the quotient topology from `V ∖ {0}`; the action of `G` on
`P(V)` induced by a representation `ρ` is `TopComb.projectiveMulAction ρ`. The antipodal action of
`ℤ/2` on `Sⁿ` is the action of the group `ℤˣ = {1, -1}` by signs.
-/

@[expose] public section

open MulAction Metric Set TopComb

open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace TomDieck

/-- **Display I.(2.7)**, real projective space (p. 13). The antipodal action of `ℤ/2 = {1, -1}` on
`Sⁿ` is free, and its orbit space is homeomorphic to the space `P(ℝⁿ⁺¹)` of one-dimensional
subspaces of `ℝⁿ⁺¹`: the orbit of `x` corresponds to the line spanned by `x`. -/
theorem display_I_2_7_real_projective (n : ℕ) :
    (∀ (u : ℤˣ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        ((u • x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : EuclideanSpace ℝ (Fin (n + 1))) =
          ((u : ℤ) : ℝ) • x.1 ∧ (u • x = x → u = 1)) ∧
      ∃ h : orbitRel.Quotient ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
          ℙ ℝ (EuclideanSpace ℝ (Fin (n + 1))),
        ∀ x, (h (Quotient.mk _ x)).submodule = Submodule.span ℝ {x.1} := by
  refine ⟨fun u x => ⟨by simp, fun h => ?_⟩, ?_⟩
  · exact IsCancelSMul.right_cancel u 1 x (h.trans (one_smul _ x).symm)
  · exact ⟨antipodalOrbitSpaceHomeomorph, fun _ => rfl⟩

/-- **Display I.(2.7)**, complex projective space (pp. 13–14). The circle group `S¹` acts freely on
`S²ⁿ⁺¹ ⊂ ℂⁿ⁺¹` by scalar multiplication, and its orbit space is homeomorphic to the space
`P(ℂⁿ⁺¹)` of one-dimensional subspaces of `ℂⁿ⁺¹`. The multiplicative group `ℂ* = ℂ ∖ {0}` acts
freely on `ℂⁿ⁺¹ ∖ {0}`, with the same orbit space. -/
theorem display_I_2_7_complex_projective (n : ℕ) :
    (∀ (z : sphere (0 : ℂ) 1) (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1),
        z • x = x → z = 1) ∧
      (∃ h : orbitRel.Quotient (sphere (0 : ℂ) 1)
          (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ≃ₜ
            ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))),
        ∀ x, (h (Quotient.mk _ x)).submodule = Submodule.span ℂ {x.1}) ∧
      (∀ (z : ℂˣ) (x : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}), z • x = x → z = 1) ∧
      ∃ h : orbitRel.Quotient ℂˣ {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} ≃ₜ
          ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))),
        ∀ x, (h (Quotient.mk _ x)).submodule = Submodule.span ℂ {x.1} := by
  exact ⟨eq_one_of_sphere_smul_eq, ⟨sphereOrbitSpaceHomeomorph, fun _ => rfl⟩,
    eq_one_of_units_smul_eq, nonzeroOrbitSpaceHomeomorph, fun _ => rfl⟩

/-- **Display I.(2.7)**, the manifold structure of `ℂPⁿ` (p. 13). The orbit space `S²ⁿ⁺¹/S¹`, here
TauCeti's `ComplexProjectiveSpace n`, the quotient of `S²ⁿ⁺¹` by the relation of lying in the same
orbit, is a compact Hausdorff space with an atlas of charts in `ℂⁿ`, the quotients of the
homogeneous coordinates, whose coordinate changes are holomorphic; the real dimension of `ℂⁿ` is
`2n`. -/
theorem display_I_2_7_complex_projective_manifold (n : ℕ) :
    (IsOpenQuotientMap (TauCeti.ComplexProjectiveSpace.mk n) ∧
      ∀ x y, TauCeti.ComplexProjectiveSpace.mk n x = TauCeti.ComplexProjectiveSpace.mk n y ↔
        x ∈ orbit (sphere (0 : ℂ) 1) y) ∧
    CompactSpace (TauCeti.ComplexProjectiveSpace n) ∧ T2Space (TauCeti.ComplexProjectiveSpace n) ∧
      IsManifold 𝓘(ℂ, Fin n → ℂ) ω (TauCeti.ComplexProjectiveSpace n) ∧
      Module.finrank ℝ (Fin n → ℂ) = 2 * n :=
  ⟨⟨TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n,
    TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff n⟩, inferInstance, inferInstance, inferInstance, by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]⟩

/-- **Display I.(2.8)**, fixed points on `P(V)` (p. 14). Let `V` be a complex representation of a
topological group `G`. Then `g · [v] = [g v]` defines a continuous action of `G` on `P(V)`. A line
`p` is a fixed point exactly if it is invariant under `G`, and `p ↦ p` is a bijection of `P(V)^G`
with the set of one-dimensional subrepresentations of `V`. -/
theorem display_I_2_8 {G V : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    letI := projectiveMulAction π.toRepresentation
    ContinuousSMul G (ℙ ℂ V) ∧
      (∀ (g : G) (p : ℙ ℂ V), (g • p).submodule = p.submodule.map (π g).toLinearMap) ∧
      (∀ p : ℙ ℂ V, p ∈ fixedPoints G (ℙ ℂ V) ↔ ∀ g, ∀ v ∈ p.submodule, π g v ∈ p.submodule) ∧
      ∃ e : fixedPoints G (ℙ ℂ V) ≃
          {σ : Subrepresentation π.toRepresentation // Module.finrank ℂ σ.toSubmodule = 1},
        ∀ p, (e p).1.toSubmodule = p.1.submodule :=
  ⟨continuousSMul_projectiveMulAction π hπ, submodule_projectiveMulAction_smul _,
    mem_fixedPoints_projective_iff _, fixedPointsEquivOneDimensional _,
    coe_fixedPointsEquivOneDimensional _⟩

/-- **Display I.(2.8)**, non-abelian groups (p. 14). A compact Hausdorff group `G` (in particular a
compact Lie group) that is not abelian has an irreducible continuous complex representation `V` of
dimension greater than one. For every such `V` the fixed point set `P(V)^G` is empty. If a trivial
representation is added, `W = V ⊕ ℂ`, then `P(W)` has a single fixed point, which corresponds to
the subspace `0 × ℂ`. -/
theorem display_I_2_8_nonabelian {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (hG : ¬ ∀ x y : G, x * y = y * x) :
    (∃ (n : ℕ) (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n))),
        Continuous π ∧ π.toRepresentation.IsIrreducible ∧ 1 < n) ∧
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V), ρ.IsIrreducible →
        1 < Module.finrank ℂ V →
        (letI := projectiveMulAction ρ; fixedPoints G (ℙ ℂ V)) = ∅ ∧
          ∃ p : ℙ ℂ (V × ℂ), p.submodule = Submodule.prod ⊥ ⊤ ∧
            (letI := projectiveMulAction (ρ.prod (Representation.trivial ℂ G ℂ));
              fixedPoints G (ℙ ℂ (V × ℂ))) = {p} := by
  push Not at hG
  obtain ⟨x, y, hxy⟩ := hG
  exact ⟨exists_isIrreducible_one_lt_finrank ℂ hxy, fun ρ hρ h =>
    ⟨fixedPoints_projective_eq_empty ρ hρ h, fixedPoints_projective_prod ρ _ hρ h
      (Module.finrank_self ℂ)⟩⟩

/-- **Display I.(2.8)**, the fixed point set in general (p. 14). Let `V` be a finite-dimensional
complex representation of a group `G`, and for a homomorphism `χ : G → ℂ*` let
`U(χ) = {v | g v = χ(g) v for all g ∈ G}`, a `G`-subspace of `V`.

* A subspace `U ⊆ V` has the property that each line in `U` is `G`-invariant exactly if it is
  contained in some `U(χ)`.
* `P(V)^G` is the union of the projective spaces `P(U(χ))`, the images of the closed embeddings
  `ℙ ℂ U(χ) → ℙ ℂ V`. These sets are pairwise disjoint, only finitely many of them are nonempty,
  and each is open and closed in `P(V)^G`: the union is a topological disjoint union. -/
theorem display_I_2_8_decomposition {G V : Type*} [Group G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    letI := projectiveMulAction ρ
    (∀ U : Submodule ℂ V, (∀ p : ℙ ℂ V, p.submodule ≤ U → p ∈ fixedPoints G (ℙ ℂ V)) ↔
        ∃ χ : G →* ℂˣ, U ≤ weightSubspace ρ χ) ∧
      fixedPoints G (ℙ ℂ V) = ⋃ χ, projectiveWeight ρ χ ∧
      (∀ χ, Topology.IsClosedEmbedding (Projectivization.map (weightSubspace ρ χ).subtype
          (weightSubspace ρ χ).subtype_injective) ∧
        range (Projectivization.map (weightSubspace ρ χ).subtype
          (weightSubspace ρ χ).subtype_injective) = projectiveWeight ρ χ) ∧
      Pairwise (Function.onFun Disjoint (projectiveWeight ρ)) ∧
      {χ | (projectiveWeight ρ χ).Nonempty}.Finite ∧
      ∀ χ, IsClopen ((↑) ⁻¹' projectiveWeight ρ χ : Set (fixedPoints G (ℙ ℂ V))) :=
  ⟨fun _ => forall_line_mem_fixedPoints_iff ρ, fixedPoints_projective_eq_iUnion ρ,
    fun _ => ⟨Projectivization.isClosedEmbedding_map _ _, range_projectivization_map_subtype _⟩,
    pairwise_disjoint_projectiveWeight ρ, finite_setOf_projectiveWeight_nonempty ρ,
    fun χ => ⟨(isClosed_projectiveWeight ρ χ).preimage continuous_subtype_val,
      isOpen_projectiveWeight ρ χ⟩⟩

end TomDieck
