module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ManifoldPart
public import TopComb.TransformationGroups.SliceTheorem
public import TopComb.TransformationGroups.MappingCylinderDisk
public import TopComb.TransformationGroups.CodimensionOneCompact

/-!
# Mapping cylinders and compact manifolds with orbits of codimension one: Section IV.8

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): the remark after Theorem IV.8.1 and Theorem IV.8.2 of Section IV.8 (p. 206).

Encodings. As in Sections IV.3 and IV.4: a compact Lie group `G` (`LieGroup I ∞ G`) acts
continuously and locally smoothly on a topological `n`-manifold `M` (Hausdorff, second countable,
with charts to `ℝⁿ`), with connected orbit space `M* = M/G`; `H` is a principal isotropy group and
`d = dim G/H` is the dimension of the principal orbits, so that `d = n - 1` is `n = d + 1`. Orbit
spaces are `MulAction.orbitRel.Quotient` and `π : M → M*` is `Quotient.mk (orbitRel G M)`.

The mapping cylinder `M_f` of `f : X → Y` is `TauCeti.MappingCylinder f`, the cylinder `I × X`
glued to `Y` along `(1, x) ↦ f x`; its points are `mkCyl f (t, x)` and `mkBase f y`, and its face
`{0} × X` is `incl f`. The book's top face `G/H` of the mapping cylinder of `G/H → G/K` is the face
`{0} × G/H`, and its base `G/K` is glued at `t = 1`. For an equivariant map `φ` the group acts on
`TauCeti.MappingCylinder φ.toContinuousMap` by `g • [t, x] = [t, g x]` and `g • y = g y`
(`TopComb.MappingCylinder.instMulAction`); the canonical map `G/H → G/K`, `g H ↦ g K`, is
`TopComb.cosetProjection`. The statements install `IsTopologicalGroup G`, a consequence of
`LieGroup I ∞ G` (`topologicalGroup_of_lieGroup`), with `haveI`, as this action is built from
continuous translations of `G/H` and `G/K`.

"`K` acts orthogonally on `V`" is a continuous homomorphism `ρ : K →* O(m)` acting on
`V = ℝᵐ` through `TopComb.orthogonalMulAction ρ` (installed with `letI`); the unit disk `D` is
`TopComb.closedBallSubMulAction _ 1`, and `G ×_K D` is `TopComb.TwistedProduct K D`. The point
`(1 - t) v` of `D` is `TopComb.diskRay _ hv t` and the origin is `TopComb.diskCenter _`.

"`M` is equivalent to the union of the two mapping cylinders of `G/H → G/Kᵢ`" is stated as
`M = A₀ ∪ A₁` for closed invariant sets `Aᵢ` (`SubMulAction G M`) meeting in one orbit, with
equivariant homeomorphisms `Θᵢ` from the mapping cylinders onto `Aᵢ` which agree on the face
`G/H`. A `G/H`-bundle over `M*` with structure group `N(H)/H` is the conclusion of Theorem II.5.8
(local trivializations `(G/H) × A ≅ π⁻¹(A)`, with transitions given by right translation by maps
to `N(H)/H`, `TopComb.NormalizerQuotient H`).
-/

@[expose] public section

open Set MulAction TopComb Topology TauCeti.MappingCylinder

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I

omit [FiniteDimensional ℝ E] in
/-- **Remark after Theorem IV.8.1** (p. 206). Let `K` be a closed subgroup of `G` acting
orthogonally on `V` and transitively on the unit sphere of `V`, let `v` be a unit vector and let
`H ⊆ K` be its isotropy group in `K`. Then `G ×_K D`, `D` the unit disk in `V`, is the mapping
cylinder of the canonical equivariant map `G/H → G/K`: the map `[t, g H] ↦ [g, (1 - t) v]` is an
equivariant homeomorphism, sending the base point `g K` to `[g, 0]`. -/
theorem remark_IV_8_cylinder {K H : Subgroup G} (hK : IsClosed (K : Set G)) (hHK : H ≤ K)
    {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    (htrans : ∀ u w : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 → ‖w‖ = 1 →
      ∃ k : K, orthogonalOp ρ k u = w)
    (v : EuclideanSpace ℝ (Fin m)) (hv : ‖v‖ = 1)
    (hH : ∀ k : K, orthogonalOp ρ k v = v ↔ (k : G) ∈ H) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    letI := orthogonalMulAction ρ
    ∃ Θ : EquivariantHomeomorph G (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap)
        (TwistedProduct K (closedBallSubMulAction (norm_orthogonalMulAction_smul ρ) 1)),
      (∀ (t : unitInterval) (g : G),
        Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H))) =
          TwistedProduct.mk g (diskRay (norm_orthogonalMulAction_smul ρ) hv t)) ∧
      ∀ g : G, Θ (mkBase (cosetProjection hHK).toContinuousMap (g : G ⧸ K)) =
        TwistedProduct.mk g (diskCenter (norm_orthogonalMulAction_smul ρ)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  exact exists_equivariantHomeomorph_mappingCylinder_twistedProduct
    (norm_orthogonalMulAction_smul ρ) (orthogonalMulAction_smul_smul ρ) hHK hv hH hK
    fun u hu => htrans v u hv hu

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

/-- **Theorem IV.8.2** (p. 206). Suppose that `M` is compact and `d = n - 1`. If every orbit is
principal, then `M` is a `G/H`-bundle over `M* ≈ S¹` with structure group `N(H)/H`. Otherwise,
there are two nonprincipal orbits of types `G/Kᵢ`, `i = 0, 1`, with `Kᵢ ⊇ H` (`H` being the
principal isotropy group). Moreover, the `Kᵢ` may be chosen so that `M` is equivalent to the
union of the two mapping cylinders of `G/H → G/Kᵢ`, `i = 0, 1`. -/
theorem theorem_IV_8_2 [CompactSpace M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hn : n = d + 1) :
    ((∀ x : M, IsPrincipalOrbit G x) →
      Nonempty (orbitRel.Quotient G M ≃ₜ Circle) ∧
      (∀ q : orbitRel.Quotient G M, ∃ (A : Set (orbitRel.Quotient G M))
          (φ : (G ⧸ H) × A ≃ₜ ↥(Quotient.mk (orbitRel G M) ⁻¹' A)),
          IsOpen A ∧ q ∈ A ∧ (∀ p, Quotient.mk (orbitRel G M) (φ p : M) = p.2) ∧
            ∀ (g : G) (p : (G ⧸ H) × A), (φ (g • p.1, p.2) : M) = g • (φ p : M)) ∧
      ∀ (A B : Set (orbitRel.Quotient G M))
        (φA : (G ⧸ H) × A ≃ₜ ↥(Quotient.mk (orbitRel G M) ⁻¹' A))
        (φB : (G ⧸ H) × B ≃ₜ ↥(Quotient.mk (orbitRel G M) ⁻¹' B)),
        (∀ p, Quotient.mk (orbitRel G M) (φA p : M) = p.2) →
        (∀ (g : G) (p : (G ⧸ H) × A), (φA (g • p.1, p.2) : M) = g • (φA p : M)) →
        (∀ p, Quotient.mk (orbitRel G M) (φB p : M) = p.2) →
        (∀ (g : G) (p : (G ⧸ H) × B), (φB (g • p.1, p.2) : M) = g • (φB p : M)) →
        ∃ θ : C(↥(A ∩ B), NormalizerQuotient H), ∀ (q : G ⧸ H) (b : ↥(A ∩ B)),
          (φA (q, ⟨b, b.2.1⟩) : M) = φB (rightTranslate (θ b) q, ⟨b, b.2.2⟩)) ∧
    ((∃ x : M, ¬IsPrincipalOrbit G x) →
      haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
      ∃ (x₀ x₁ : M) (K₀ K₁ : Subgroup G) (h₀ : H ≤ K₀) (h₁ : H ≤ K₁),
        stabilizer G x₀ = K₀ ∧ stabilizer G x₁ = K₁ ∧
        ¬IsPrincipalOrbit G x₀ ∧ ¬IsPrincipalOrbit G x₁ ∧
        Quotient.mk (orbitRel G M) x₀ ≠ Quotient.mk (orbitRel G M) x₁ ∧
        (∀ x : M, ¬IsPrincipalOrbit G x → Quotient.mk (orbitRel G M) x = Quotient.mk _ x₀ ∨
          Quotient.mk (orbitRel G M) x = Quotient.mk _ x₁) ∧
        ∃ (A₀ A₁ : SubMulAction G M)
          (Θ₀ : EquivariantHomeomorph G
            (TauCeti.MappingCylinder (cosetProjection h₀).toContinuousMap) A₀)
          (Θ₁ : EquivariantHomeomorph G
            (TauCeti.MappingCylinder (cosetProjection h₁).toContinuousMap) A₁),
          IsClosed (A₀ : Set M) ∧ IsClosed (A₁ : Set M) ∧ (A₀ : Set M) ∪ A₁ = univ ∧
          (∃ x : M, (A₀ : Set M) ∩ A₁ = orbit G x) ∧
          (∀ q : G ⧸ H, (Θ₀ (incl _ q) : M) = Θ₁ (incl _ q)) ∧
          (∀ g : G, (Θ₀ (mkBase _ (g : G ⧸ K₀)) : M) = g • x₀) ∧
          ∀ g : G, (Θ₁ (mkBase _ (g : G ⧸ K₁)) : M) = g • x₁) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  have hn' : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have hD : Dense {q : orbitRel.Quotient G M | IsLocallyEuclideanAt q 1} := by
    have := dense_isLocallyEuclideanAt_orbitSpace hG hM hn' hH hd
    rwa [show n - d = 1 by omega] at this
  have : CompletelyRegularSpace M := inferInstance
  refine ⟨fun hall => ?_, fun hnp => codimOne_compact_mappingCylinders hG hM hD hH hnp⟩
  have hX : ∀ x : M, IsOrbitOfType (orbit G x) H := fun x =>
    orbitTypeOf_eq_mk_iff_isOrbitOfType.1 ((isPrincipalOrbit_iff_mem_pointsOfType hH).1 (hall x))
  refine ⟨?_, exists_localTrivialization_of_lieGroup I hX,
    fun _ _ φA φB hA hAG hB hBG => exists_transition_of_isOrbitOfType hX φA φB hA hAG hB hBG⟩
  rcases orbitSpace_codimOne_compact_cases hG hM hD with ⟨e, he⟩ | ⟨hc, -⟩
  · exact absurd (hall (e.symm 0).out) fun h => ((he _).2
      (Or.inl (by rw [Quotient.out_eq, e.apply_symm_apply]; rfl))) h
  · exact hc

end CompactTransformationGroups
