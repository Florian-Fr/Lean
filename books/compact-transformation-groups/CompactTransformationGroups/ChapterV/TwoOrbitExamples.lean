module

public import TopComb.TransformationGroups.TwoOrbitExamples.HomogeneousPairs
public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicTorusBundle
public import TopComb.TransformationGroups.TwoOrbitExamples.SigmaPullback
public import TopComb.TransformationGroups.TwoOrbitExamples.UnitaryRealization
public import TopComb.TransformationGroups.TwoOrbitExamples.UnitaryTorusBundle
public import TopComb.TransformationGroups.OverHigherDisksNormalizer

/-!
# Examples V.5.2 and V.6.3: manifolds, torus fixed sets, `Sp(n)` over `D⁵`, and `Σ_k^{2n-1}`

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Example V.5.2 (pp. 251–252) and Example V.6.3 (pp. 257–260).

Encodings for Example V.5.2, `U(n)` over `D³`, as in
`CompactTransformationGroups/ChapterV/Plumbing.lean`: `n = m + 2`; a `U(n)`-space `W` over `D³` with
orbit type `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the interior is a
`TopComb.SpaceOver (TopComb.diskOrbitType m) W`, `c₁(σ)` is the clutching degree of its singular
bundle, and `T = TopComb.unitaryTorus m` is the torus of the matrices `diag(1, z₂, …, z_n)`.

Encodings for `Sp(n)` over `D⁵`, `n = m + 2`.
* `Sp(n)` is `TopComb.QuatUnitary (Fin 2 ⊕ Fin m)`, the group of the `n × n` matrices `A` over
  `ℍ` with `A* A = A A* = 1`, acting on the columns `ℍⁿ` from the left. `Sp(n - 1)` and
  `Sp(n - 2)` are the subgroups `TopComb.quatStabOne m` and `TopComb.quatStabTwo m` fixing the
  first, and the first two, basis vectors.
* `D⁵` is the closed unit ball `TopComb.DiskFive` of `ℍ × ℝ`. An `Sp(n)`-space `W` over `D⁵` with
  orbit type `Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior is a
  `TopComb.SpaceOver (TopComb.quatDiskOrbitType m) W`.
* The characteristic class `[σ] ∈ H⁴(S⁴; π₃(S³)) ≅ ℤ` is `TopComb.quatClass s ∈ ℤ`: the degree of
  the clutching function `φ : S³ → S³` of the singular bundle, where
  `a₋(z) = diag(φ(z), 1, …, 1) a₊(z)`, `|z| = 1`, for sections `a₊, a₋` with isotropy groups
  `Sp(n - 1)` over the two hemispheres of `S⁴`.
* `S^{8n-1}` is `TopComb.QuatPairSphere m`, the unit sphere of `ℍⁿ × ℍⁿ`, and `Sp(n)` acts by
  `g (u, v) = (g u, g v)`.
* `T` is `TopComb.quatTorus m`, the torus of the matrices `diag(1, z₂, …, z_n)`, `z_i ∈ S¹ ⊆ ℂ ⊆ ℍ`.
* The reflection of `D⁵` is `f(z, t) = (z, -t)`, and `f^* W` is `TopComb.SpaceOver.quatReflect s`,
  the same `Sp(n)`-space with its orbit map followed by `f`.

An "`r`-manifold with a locally smooth action" is a space that is locally homeomorphic to `ℝʳ`
(`TopComb.Cech.IsLocallyEuclidean r W`) with `TopComb.IsLocallySmooth G W`. Homology spheres are
integral Čech cohomology spheres `TopComb.Cech.IsIntCohomologySphere`. A principal `G`-bundle is a
projection with equivariant charts, `TopComb.HasEquivariantCharts`.

Encodings for Example V.6.3, as in `CompactTransformationGroups/ChapterV/LensClassification.lean`
and `CompactTransformationGroups/ChapterV/SecondClassification.lean`: an `O(n)`-space over `D²` with
orbit type `O(n)/O(n - 1)` over the circle and `O(n)/O(n - 2)` over the interior is a
`TopComb.SpaceOver (TopComb.diskOrbitStructure n) W`, and `Σ_k^{2n-1}` is
`TopComb.sigmaSpaceOver hn k`, for `k ∈ ℤ`.

* `U(n)` over `D³`: `example_V_5_2_homogeneous`, `example_V_5_2_manifold`,
  `example_V_5_2_realization`, `example_V_5_2_torus_bundle`, `example_V_5_2_torus_sphere`.
* `Sp(n)` over `D⁵`: `example_V_5_2_quaternionic_linear`, `example_V_5_2_quaternionic_homogeneous`,
  `example_V_5_2_quaternionic_manifold`, `example_V_5_2_quaternionic_classification`,
  `example_V_5_2_quaternionic_reflection`, `example_V_5_2_quaternionic_torus`,
  `example_V_5_2_quaternionic_homology_spheres`.
* `O(n)` over `D²`: `example_V_6_3_manifold`, `example_V_6_3_sigma_invariant`,
  `example_V_6_3_pullback`, `example_V_6_3_cyclic`.
-/

@[expose] public section

noncomputable section

open Metric MulAction Matrix Quaternion TopComb

open scoped TopComb.SecondClassification

namespace CompactTransformationGroups

/-! ### Example V.5.2, `U(n)` over `D³` -/

/-- **Example V.5.2, the groups** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (p. 251)). For `G = U(n)`, `K = U(n - 1)` and `H = U(n - 2)`, `n ≥ 2`:
`N(H)/H ≅ U(2)` and `N(K)/K ≅ U(1)` as topological groups, and up to equivalence there is exactly
one equivariant map `G/H → G/K`. (In the first statement `U(n)` consists of matrices with rows
`0, …, n - 1`, in the other two of block matrices, `n = m + 2`; `H` is in both the subgroup fixing
the first two basis vectors.) -/
theorem example_V_5_2_homogeneous :
    (∀ n, 2 ≤ n →
      Nonempty (NormalizerQuotient (pairStabilizer n) ≃ₜ* unitaryGroup (Fin 2) ℂ)) ∧
    ∀ m : ℕ,
      Nonempty (NormalizerQuotient (unitaryStabOne m) ≃ₜ* Circle) ∧
      Nonempty (EquivariantMap (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)
        (unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabTwo m)
        (unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabOne m)) ∧
      ∀ φ ψ : EquivariantMap (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)
        (unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabTwo m)
        (unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabOne m), AreEquivalentMaps φ ψ :=
  ⟨fun _ hn => ⟨normalizerUnitaryEquiv hn⟩, fun _ =>
    ⟨nonempty_normalizerQuotient_unitary.map ContinuousMulEquiv.symm,
      ⟨homogeneousMap _ _ 1 fun h hh => by simpa using unitaryStabTwo_le_one hh⟩,
      areEquivalentMaps_unitary⟩⟩

/-- **Example V.5.2, realization** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (p. 251)). Every integer `k` is the class `c₁(σ)` of a Hausdorff `U(n)`-space over
`D³`, `n = m + 2`, with orbit type `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the
interior. -/
theorem example_V_5_2_realization (m : ℕ) (k : ℤ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W)
      (_ : ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W) (_ : T2Space W)
      (s : SpaceOver (diskOrbitType m) W),
      clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) = k :=
  exists_spaceOver_clutchingDegree_eq m k

section Unitary

variable {m : ℕ} {W : Type} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W]

/-- **Example V.5.2, the spaces are manifolds** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.5.2 (p. 251)). Every Hausdorff `U(n)`-space `W` over `D³` with orbit type
`U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the interior is a compact `(4n - 1)`-manifold,
and the action of `U(n)` is locally smooth. -/
theorem example_V_5_2_manifold (s : SpaceOver (diskOrbitType m) W) :
    CompactSpace W ∧ Cech.IsLocallyEuclidean (4 * (m + 2) - 1) W ∧
      IsLocallySmooth (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W :=
  ⟨compactSpace_of_spaceOver_diskThree s, unitaryOverDisk_isLocallyEuclidean s,
    unitaryOverDisk_isLocallySmooth s⟩

/-- **Example V.5.2, `W^T → S²`** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (p. 252)). For the torus `T` of the matrices `diag(1, z₂, …, z_n)`, the circle `S¹`
acts on `W^T` by `z w = diag(z, 1, …, 1) w`, and the projection `W^T → S²` is a principal
`S¹`-bundle. It is associated with the singular bundle `σ`: the map `(g, w) ↦ g w` makes
`σ = U(n)/U(n - 1) ×_{S¹} W^T`, that is, `U(n) × W^T → σ` is a quotient map, and `g w = g' w'`
exactly when `w' = z w` and `g' diag(z, 1, …, 1) ∈ g U(n - 1)` for some `z ∈ S¹`. -/
theorem example_V_5_2_torus_bundle (s : SpaceOver (diskOrbitType m) W) :
    (∀ (z : Circle) (w : fixedPoints (unitaryTorus m) W),
      ((z • w : fixedPoints (unitaryTorus m) W) : W) = circleU (m := m) z • (w : W)) ∧
    (∀ w : fixedPoints (unitaryTorus m) W,
      (unitaryTorusProj s w : EuclideanSpace ℝ (Fin 3)) = s.proj (w : W)) ∧
    HasEquivariantCharts Circle (unitaryTorusProj s) ∧
    (∀ g (w : fixedPoints (unitaryTorus m) W), (torusExtension s (g, w) : W) = g • (w : W)) ∧
    Topology.IsQuotientMap (torusExtension s) ∧
    ∀ g g' (w w' : fixedPoints (unitaryTorus m) W),
      torusExtension s (g, w) = torusExtension s (g', w') ↔
        ∃ z : Circle, w' = z • w ∧ g⁻¹ * (g' * circleU z) ∈ unitaryStabOne m :=
  ⟨fun _ _ => rfl, fun _ => rfl, hasEquivariantCharts_unitaryTorusProj s, fun _ _ => rfl,
    isQuotientMap_torusExtension s, torusExtension_eq_iff s⟩

/-- **Example V.5.2, when `W^T` is a sphere** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.5.2 (p. 252)). `W^T` is a homology `3`-sphere if and only if `c₁(σ) = ±1`; if it
is a homology sphere of any dimension, then it is homeomorphic to `S³`. -/
theorem example_V_5_2_torus_sphere (s : SpaceOver (diskOrbitType m) W) :
    (Cech.IsIntCohomologySphere (fixedPoints (unitaryTorus m) W) 3 ↔
      clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) = 1 ∨
        clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) = -1) ∧
    ∀ r, Cech.IsIntCohomologySphere (fixedPoints (unitaryTorus m) W) r →
      Nonempty (fixedPoints (unitaryTorus m) W ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  have h := fixedPoints_unitaryTorus_sphere_tfae s
  refine ⟨Iff.trans ⟨fun h3 => (h.out 1 3).1 (Exists.intro 3 h3), fun h1 => ?_⟩ Int.natAbs_eq_iff,
    fun r hr => (h.out 1 2).1 (Exists.intro r hr)⟩
  obtain ⟨e⟩ := (h.out 3 2).1 h1
  exact isIntCohomologySphere_sphereThree.of_homeomorph e.symm

end Unitary

/-! ### Example V.5.2, `Sp(n)` over `D⁵` -/

/-- **Example V.5.2, the linear action of `Sp(n)`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)). `S^{8n-1}`, the unit sphere of the space
`ℍⁿ × ℍⁿ` of real dimension `8n`, with the diagonal action of `Sp(n)`, `n = m + 2`, is an
`Sp(n)`-space over `D⁵` by the orbit map `(u, v) ↦ (2 v* u, |u|² - |v|²) ∈ ℍ × ℝ`, with orbit type
`Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior. Its characteristic class
is `1`. -/
theorem example_V_5_2_quaternionic_linear (m : ℕ) :
    (∀ (g : QuatUnitary (Fin 2 ⊕ Fin m)) (x : QuatPairSphere m) (j : Fin 2),
      (g • x).col j = g.1 *ᵥ x.col j) ∧
    (∃ e : QuatPairSphere m ≃ₜ sphere (0 : PiLp 2 fun _ : (Fin 2 ⊕ Fin m) × Fin 2 => ℍ[ℝ]) 1,
      ∀ x i j, (e x : PiLp 2 fun _ : (Fin 2 ⊕ Fin m) × Fin 2 => ℍ[ℝ]) (i, j) = x.col j i) ∧
    Module.finrank ℝ (PiLp 2 fun _ : (Fin 2 ⊕ Fin m) × Fin 2 => ℍ[ℝ]) = 8 * (m + 2) ∧
    (∀ x : QuatPairSphere m, ((quatSphereSpaceOver m).proj x : WithLp 2 (ℍ[ℝ] × ℝ)) =
      WithLp.toLp 2 ((2 : ℝ) • ∑ i, star (x.col 1 i) * x.col 0 i,
        ∑ i, ‖x.col 0 i‖ ^ 2 - ∑ i, ‖x.col 1 i‖ ^ 2)) ∧
    (∀ x : QuatPairSphere m, orbitTypeOf (QuatUnitary (Fin 2 ⊕ Fin m)) x =
      if ‖((quatSphereSpaceOver m).proj x : WithLp 2 (ℍ[ℝ] × ℝ))‖ = 1 then
        OrbitType.mk (quatStabOne m) else OrbitType.mk (quatStabTwo m)) ∧
    quatClass (quatSphereSpaceOver m) = 1 :=
  ⟨fun _ _ _ => rfl, ⟨Homeomorph.refl _, fun _ _ _ => rfl⟩, finrank_quatPairs,
    fun _ => rfl, (quatSphereSpaceOver m).orbitTypeOf_eq, quatClass_quatSphere⟩

/-- **Example V.5.2, the groups `Sp(n - 2) ⊆ Sp(n - 1) ⊆ Sp(n)`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)). `Sp(n)`, `n = m + 2`, is a compact Lie group;
`N(Sp(n - 1))/Sp(n - 1)` is the group `S³` of the unit quaternions; and up to equivalence there is
exactly one equivariant map `Sp(n)/Sp(n - 2) → Sp(n)/Sp(n - 1)`. -/
theorem example_V_5_2_quaternionic_homogeneous (m : ℕ) :
    CompactSpace (QuatUnitary (Fin 2 ⊕ Fin m)) ∧
    TopologicalGroup.IsFiniteDimRealLieGroup (QuatUnitary (Fin 2 ⊕ Fin m)) ∧
    Nonempty (NormalizerQuotient (quatStabOne m) ≃ₜ* sphere (0 : ℍ[ℝ]) 1) ∧
    Nonempty (EquivariantMap (QuatUnitary (Fin 2 ⊕ Fin m))
      (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabTwo m)
      (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m)) ∧
    ∀ φ ψ : EquivariantMap (QuatUnitary (Fin 2 ⊕ Fin m))
      (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabTwo m)
      (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m), AreEquivalentMaps φ ψ :=
  ⟨inferInstance, isFiniteDimRealLieGroup_quatUnitary _,
    nonempty_normalizerQuotient_quaternionic.map ContinuousMulEquiv.symm,
    ⟨homogeneousMap _ _ 1 fun h hh => by simpa using quatStabTwo_le_one hh⟩,
    areEquivalentMaps_quaternionic⟩

/-- **Example V.5.2, classification for `Sp(n)`** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.5.2 (p. 252)). Two Hausdorff `Sp(n)`-spaces over `D⁵`, `n = m + 2`, with orbit
type `Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior are equivalent over `D⁵`
if and only if their characteristic classes in `H⁴(S⁴; π₃(S³)) ≅ ℤ` agree, and every integer is
the class of such a space. -/
theorem example_V_5_2_quaternionic_classification (m : ℕ) :
    (∀ {W W' : Type} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]
      [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] [T2Space W] [TopologicalSpace W']
      [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W']
      [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W'] [T2Space W']
      (s : SpaceOver (quatDiskOrbitType m) W) (s' : SpaceOver (quatDiskOrbitType m) W'),
      s.Equivalent s' ↔ quatClass s = quatClass s') ∧
    ∀ k : ℤ, ∃ (W : Type) (_ : TopologicalSpace W) (_ : MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W)
      (_ : ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W) (_ : T2Space W)
      (s : SpaceOver (quatDiskOrbitType m) W), quatClass s = k :=
  ⟨fun s s' => quatOverDisk_equivalent_iff s s', exists_quatClass_eq m⟩

section Quaternionic

variable {m : ℕ} {W : Type} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]
  [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] [T2Space W]

/-- **Example V.5.2, the `Sp(n)`-spaces are manifolds** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)). Every Hausdorff `Sp(n)`-space `W` over `D⁵`,
`n = m + 2`, with orbit type `Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior
is a compact `(8n - 1)`-manifold, and the action of `Sp(n)` is locally smooth. -/
theorem example_V_5_2_quaternionic_manifold (s : SpaceOver (quatDiskOrbitType m) W) :
    CompactSpace W ∧ Cech.IsLocallyEuclidean (8 * (m + 2) - 1) W ∧
      IsLocallySmooth (QuatUnitary (Fin 2 ⊕ Fin m)) W :=
  ⟨compactSpace_of_spaceOver_diskFive s, quatOverDisk_isLocallyEuclidean s,
    quatOverDisk_isLocallySmooth s⟩

/-- **Example V.5.2, the reflection of `D⁵`** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.5.2 (p. 252)). For the reflection `f(z, t) = (z, -t)` of `D⁵`, the space `f^* W`
has the negative of the characteristic class of `W`. -/
theorem example_V_5_2_quaternionic_reflection (s : SpaceOver (quatDiskOrbitType m) W) :
    (∀ x : DiskFive, (reflectDiskFive x : WithLp 2 (ℍ[ℝ] × ℝ)) =
      WithLp.toLp 2 (x.1.fst, -x.1.snd)) ∧
    (∀ w, s.quatReflect.proj w = reflectDiskFive (s.proj w)) ∧
    quatClass s.quatReflect = -quatClass s :=
  ⟨fun _ => rfl, fun _ => rfl, quatClass_quatReflect s⟩

/-- **Example V.5.2, the fixed set of the torus for `Sp(n)`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)). Let `T ⊆ Sp(n - 1)` be the torus of the matrices
`diag(1, z₂, …, z_n)`, `z_i ∈ S¹`. Then `W^T` consists of the points with isotropy group
`Sp(n - 1)`, which lie over `S⁴`; the group `S³` acts on `W^T` by `q w = diag(q, 1, …, 1) w`, and
`W^T → S⁴` is a principal `S³`-bundle. `W^T` is a homology `7`-sphere if and only if the
characteristic class of `W` is `±1`; if it is a homology sphere of any dimension, then it is
homeomorphic to `S⁷`. -/
theorem example_V_5_2_quaternionic_torus (s : SpaceOver (quatDiskOrbitType m) W) :
    (∀ g : QuatUnitary (Fin 2 ⊕ Fin m), g ∈ quatTorus m ↔
      ∃ t : Fin (m + 1) → Circle, g.1 = Matrix.diagonal fun i =>
        (((Sum.elim ![1, t 0] (fun j => t j.succ) i : Circle) : ℂ) : ℍ[ℝ])) ∧
    (∀ w : W, w ∈ fixedPoints (quatTorus m) W ↔
      stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) w = quatStabOne m ∧
        ‖(s.proj w : WithLp 2 (ℍ[ℝ] × ℝ))‖ = 1) ∧
    (∀ (q : sphere (0 : ℍ[ℝ]) 1) (w : fixedPoints (quatTorus m) W),
      ((q • w : fixedPoints (quatTorus m) W) : W) = quatU (m := m) q • (w : W)) ∧
    (∀ w : fixedPoints (quatTorus m) W,
      (quatTorusProj s w : WithLp 2 (ℍ[ℝ] × ℝ)) = s.proj (w : W)) ∧
    HasEquivariantCharts (sphere (0 : ℍ[ℝ]) 1) (quatTorusProj s) ∧
    (Cech.IsIntCohomologySphere (fixedPoints (quatTorus m) W) 7 ↔
      quatClass s = 1 ∨ quatClass s = -1) ∧
    ∀ r, Cech.IsIntCohomologySphere (fixedPoints (quatTorus m) W) r →
      Nonempty (fixedPoints (quatTorus m) W ≃ₜ sphere (0 : PiLp 2 fun _ : Fin 2 => ℍ[ℝ]) 1) := by
  have h := fixedPoints_quatTorus_sphere_tfae s
  refine ⟨fun g => ⟨?_, ?_⟩, mem_fixedPoints_quatTorus_iff s, fun _ _ => rfl, fun _ => rfl,
    hasEquivariantCharts_quatTorusProj s,
    Iff.trans ⟨fun h3 => (h.out 1 3).1 (Exists.intro 7 h3), fun h1 => ?_⟩ Int.natAbs_eq_iff,
    fun r hr => (h.out 1 2).1 (Exists.intro r hr)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht.symm⟩
  · obtain ⟨e⟩ := (h.out 3 2).1 h1
    exact isIntCohomologySphere_sphereSeven.of_homeomorph e.symm

/-- **Example V.5.2, the homology spheres for `Sp(n)`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)). Let `W` be a Hausdorff `Sp(n)`-space over `D⁵`,
`n = m + 2`, with orbit type `Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior.
Then `W` is an integral Čech cohomology `(8n - 1)`-sphere if and only if its characteristic class is
`±1`. If `W` is an integral Čech cohomology sphere of any dimension, then `W` is equivalent over
`D⁵` to `S^{8n-1}` with the linear action or to its image under the reflection of `D⁵`; so up to
equivalence of `Sp(n)`-spaces the linear action is the only one of this kind on a homology
sphere. -/
theorem example_V_5_2_quaternionic_homology_spheres (s : SpaceOver (quatDiskOrbitType m) W) :
    (Cech.IsIntCohomologySphere W (8 * (m + 2) - 1) ↔ quatClass s = 1 ∨ quatClass s = -1) ∧
    (∀ r, Cech.IsIntCohomologySphere W r →
      s.Equivalent (quatSphereSpaceOver m) ∨ s.Equivalent (quatSphereSpaceOver m).quatReflect) ∧
    ∀ r, Cech.IsIntCohomologySphere W r →
      Nonempty (EquivariantHomeomorph (QuatUnitary (Fin 2 ⊕ Fin m)) W (QuatPairSphere m)) :=
  ⟨(quatOverDisk_isIntCohomologySphere_iff s).trans Int.natAbs_eq_iff,
    fun _ h => quatOverDisk_equivalent_or_reflect s h,
    fun _ h => nonempty_equivariantHomeomorph_quatPairSphere s h⟩

end Quaternionic

/-! ### Example V.6.3 -/

section Orthogonal

variable {n : ℕ} (hn : 2 ≤ n)

/-- **Example V.6.3, the spaces** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.6.3 (p. 257)). Every Hausdorff `O(n)`-space `W` over `D²`, `n ≥ 2`, with orbit type
`O(n)/O(n - 1)` over the circle and `O(n)/O(n - 2)` over the interior is proper, it is a
`(2n - 1)`-manifold, and the action of `O(n)` is locally smooth. -/
theorem example_V_6_3_manifold {W : Type} [TopologicalSpace W]
    [MulAction (orthogonalGroup (Fin n) ℝ) W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    [T2Space W] (s : SpaceOver (diskOrbitStructure n) W) :
    IsProper.{0, 0, 0, 0} (orthogonalStabilizer_two_le_one hn) diskCollar s ∧
      Cech.IsLocallyEuclidean (2 * n - 1) W ∧ IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W :=
  ⟨orthogonalOverDisk_isProper hn s, orthogonalOverDisk_isLocallyEuclidean hn s,
    orthogonalOverDisk_isLocallySmooth hn s⟩

/-- **Example V.6.3, the invariant of `Σ_k^{2n-1}`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.6.3 (pp. 257–258)). Let `n ≥ 2`, `G = O(n)`, `K = O(n - 1)`,
`H = O(n - 2)`, `X = D²`, and let `ρ = G/H ×_N P` for a principal `N`-bundle `P` over the
interior part `X₁`. There is a bijection `Ψ` of the equivalence classes of proper `O(n)`-spaces over
`D²` with regular bundle `ρ` with `ℤ₊ = ℕ`, such that
* the class of `Y(ρ, (Q, f))` goes to the absolute value of the degree of the map
  `g : S¹ → N ⧸ S ≅ S¹` of the section of `f`, as in `corollary_V_6_2` and
  `example_V_6_3_orthogonal`;
* the class of `Σ_k^{2n-1}` goes to `|k|`, for every `k ∈ ℤ`. -/
theorem example_V_6_3_sigma_invariant {P : Type} [TopologicalSpace P] [T2Space P]
    [MulAction (NormalizerQuotient (orthogonalStabilizer n 2)) P] {pP : P → diskCollar.regular}
    (hP : HasEquivariantCharts (NormalizerQuotient (orthogonalStabilizer n 2)) pP) :
    ∃ Ψ : ProperSpaceClasses (orthogonalStabilizer_two_le_one hn) diskCollar hP
        diskOrbitStructure_of_forall_ne ≃ ℕ,
      (∀ (e : NormalizerQuotient (orthogonalStabilizer n 2) × diskCollar.regular ≃ₜ P),
        (∀ m m' x, e (m * m', x) = m • e (m', x)) → (∀ m x, pP (e (m, x)) = x) →
        ∀ {Q : Type} [TopologicalSpace Q] [T2Space Q]
          [MulAction (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) Q]
          {pQ : Q → Circle} {f : Q → regularTop diskCollar hP}
          (hf : IsReduction (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) pQ
            (regularTopProj diskCollar hP) f)
          (g : C(Circle, OrthogonalNormalizerCosets hn)),
          (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ :
            NormalizerQuotient (orthogonalStabilizer n 2)) : OrthogonalNormalizerCosets hn)) →
          Ψ (Quotient.mk _ (ProperSpaceOver.ofReduction (orthogonalStabilizer_two_le_one hn)
              diskCollar hP diskOrbitStructure_of_forall_ne
              (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
              (isClosed_orthogonalStabilizer_one hn) diskOrbitStructure_onI_zero hf)) =
            (circleMapDegree (orthogonalCircle hn) g).natAbs) ∧
      ∀ k : ℤ, ∃ y : ProperSpaceOver (orthogonalStabilizer_two_le_one hn)
          diskCollar hP diskOrbitStructure_of_forall_ne,
        y.space.Equivalent (sigmaSpaceOver hn k) ∧ Ψ (Quotient.mk _ y) = k.natAbs := by
  obtain ⟨Ψ, h1, -, h3⟩ := secondClassification_orthogonal_sigma hn hP
  exact ⟨Ψ, h1, fun k => ⟨orthogonalProperSpace hn hP (sigmaSpaceOver hn k),
    ⟨EquivariantHomeomorph.refl _ _, fun _ => rfl⟩, h3 k⟩⟩

/-- **Example V.6.3, the pull-back along `z ↦ z^k`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.6.3 (pp. 259–260)). For `f_k : D² → D²`, `f_k(z) = z^k`, `k ≥ 1`,
the pull-back `f_k^* Σ_j^{2n-1}` is equivalent over `D²` to `Σ_{jk}^{2n-1}`; the pull-back consists
of the pairs `(z, w)` with `f_k(z) = p(w)`. -/
theorem example_V_6_3_pullback {k : ℕ} (hk : k ≠ 0) (j : ℤ) :
    (∀ z, (diskPow k z : ℂ) = (z : ℂ) ^ k) ∧
    ((sigmaSpaceOver hn j).pullback (diskPow k) (diskOrbitStructure_diskPow hk)).Equivalent
      (sigmaSpaceOver hn (j * k)) :=
  ⟨coe_diskPow k, sigmaSpaceOver_pullback_equivalent hn hk j⟩

/-- **Example V.6.3, the action of `ℤ_k × O(n)`** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.6.3 (pp. 259–260)). For `k ≥ 1` the group `ℤ_k` of the `k`-th roots of unity acts
on `Σ_k^{2n-1}`, commuting with `O(n)`, over the rotations of `D²`. It leaves the orbit over `0`
pointwise fixed and is free outside this orbit. For `k ≥ 2` its fixed point set is
`O(n)/O(n - 2)`. -/
theorem example_V_6_3_cyclic {k : ℕ} (hk : k ≠ 0) :
    ∃ (_ : MulAction (circleRoots k) (SigmaSpace n k)),
      ContinuousSMul (circleRoots k) (SigmaSpace n k) ∧
      (∀ (ζ : circleRoots k) (A : orthogonalGroup (Fin n) ℝ) (w : SigmaSpace n k),
        ζ • A • w = A • ζ • w) ∧
      (∀ (ζ : circleRoots k) (w : SigmaSpace n k),
        ((sigmaSpaceOver hn k).proj (ζ • w) : ℂ) = ζ * (sigmaSpaceOver hn k).proj w) ∧
      (∀ (ζ : circleRoots k) (w : SigmaSpace n k),
        ζ • w = w ↔ ζ = 1 ∨ ((sigmaSpaceOver hn k).proj w : ℂ) = 0) ∧
      (2 ≤ k → ∃ e : orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 2 ≃ₜ
        fixedPoints (circleRoots k) (SigmaSpace n k),
          ∀ (A : orthogonalGroup (Fin n) ℝ) q, (e (A • q) : SigmaSpace n k) = A • (e q).1) :=
  exists_cyclic_action_sigmaSpace hn hk

end Orthogonal

end CompactTransformationGroups
