module

public import TopComb.TransformationGroups.ManifoldPart

/-!
# Orbit spaces of codimension one

The discussion opening Section IV.8 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), pp. 204–205: for a compact Lie group `G` acting locally smoothly
on a space `X` with principal orbits of codimension `1` (the points of `X/G` with a neighbourhood
homeomorphic to `ℝ` are dense), the orbit space is a `1`-manifold with boundary whose boundary
points are exactly the nonprincipal orbits.

## Main results

* `TopComb.IsLocallyEuclideanAt.notMem_manifoldBoundary`: a point with a neighbourhood
  homeomorphic to `ℝᵏ⁺¹` is not a boundary point (invariance of domain);
* `TopComb.mem_manifoldBoundary_euclideanHalfSpace`: the boundary of the half-space is the
  hyperplane `x₀ = 0`;
* `TopComb.exists_homeomorph_euclideanHalfSpace_orthogonal`: the local model in codimension one,
  for an orthogonal representation of a compact Lie group `K` on `ℝᵐ` with a vector that is not
  fixed: `K` is transitive on the unit sphere and `ℝᵐ/K ≅ [0, ∞)` by the norm;
* `TopComb.mk_mem_manifoldBoundary_iff`: `G(x)` is a boundary point of `X/G` iff it is not a
  principal orbit;
* `TopComb.orbitSpace_codimOne_cases`: `X/G` is an arc, a circle, a half-line or a line, and the
  nonprincipal orbits are its end points.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function
open scoped NNReal

namespace TopComb

/-! ### Boundary points and Euclidean neighbourhoods -/

section Boundary

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- **The boundary of the half-space** is the hyperplane `x₀ = 0`. -/
theorem mem_manifoldBoundary_euclideanHalfSpace {y : EuclideanHalfSpace (k + 1)} :
    y ∈ manifoldBoundary (EuclideanHalfSpace (k + 1)) k ↔ y.1 0 = 0 :=
  mem_manifoldBoundary_iff_of_chart isManifoldWithBoundaryOfDim_euclideanHalfSpace
    (OpenPartialHomeomorph.refl _) (mem_univ y)

/-- **Euclidean space has no boundary points**, as a manifold with boundary. -/
theorem notMem_manifoldBoundary_euclideanSpace (v : EuclideanSpace ℝ (Fin (k + 1))) :
    v ∉ manifoldBoundary (EuclideanSpace ℝ (Fin (k + 1))) k := by
  have hU : IsOpen {y : EuclideanHalfSpace (k + 1) | 0 < y.1 0} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  have hf := hU.isOpenEmbedding_subtypeVal.comp (homeomorphOpenHalfSpace (k := k)).isOpenEmbedding
  rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hf, comp_apply,
    mem_manifoldBoundary_euclideanHalfSpace]
  exact (homeomorphOpenHalfSpace v).2.ne'

/-- **Points with a Euclidean neighbourhood are not boundary points.** If `x` has an open
neighbourhood homeomorphic to `ℝᵏ⁺¹`, then `x` is not a boundary point of `X` as a manifold with
boundary of dimension `k + 1` (by invariance of domain). -/
theorem IsLocallyEuclideanAt.notMem_manifoldBoundary {x : X}
    (h : IsLocallyEuclideanAt x (k + 1)) : x ∉ manifoldBoundary X k := by
  obtain ⟨φ, hφ, v, rfl⟩ := h
  rw [mem_manifoldBoundary_iff_of_isOpenEmbedding hφ]
  exact notMem_manifoldBoundary_euclideanSpace v

end Boundary

/-! ### The local model -/

section Orthogonal

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- **The local model in codimension one** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Lemma IV.4.1, p. 187, and p. 205). Let a compact Lie group `K` act orthogonally
on `ℝᵐ` with a vector that is not fixed, and let the points of `ℝᵐ/K` with a neighbourhood
homeomorphic to `ℝ` be dense. Then `K` is transitive on the unit sphere of `ℝᵐ`, and the norm
induces a homeomorphism of `ℝᵐ/K` onto the half-line `EuclideanHalfSpace 1`. -/
theorem exists_homeomorph_euclideanHalfSpace_orthogonal
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 1} →
      ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v ≠ v →
        (∀ u w : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 → ‖w‖ = 1 →
            ∃ k : K, orthogonalOp ρ k u = w) ∧
          ∃ e : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) ≃ₜ EuclideanHalfSpace 1,
            ∀ v, (e (Quotient.mk _ v)).1 0 = ‖v‖ := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro hD k₀ v₀ hk₀
  have := subsingleton_orthogonalSphere_quotient ρ hK hρ hD k₀ v₀ hk₀
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have : Nonempty (orbitRel.Quotient K h.sphere) :=
    ⟨Quotient.mk _ ⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  refine ⟨fun u w hu hw => ?_, h.coneHomeomorph.trans
    (OpenCone.homeomorphNNRealOfSubsingleton.trans nnrealHomeomorphEuclideanHalfSpace),
    fun v => ?_⟩
  · obtain ⟨k, hk⟩ := Quotient.exact (Subsingleton.elim
      (Quotient.mk (orbitRel K h.sphere) ⟨w, h.mem_sphere_iff.2 hw⟩)
      (Quotient.mk _ ⟨u, h.mem_sphere_iff.2 hu⟩))
    exact ⟨k, congrArg Subtype.val hk⟩
  · change ((OpenCone.radius (h.coneHomeomorph (Quotient.mk _ v)) : ℝ≥0) : ℝ) = ‖v‖
    rw [h.coneHomeomorph_mk, OpenCone.radius_mk, coe_nnNorm]

end Orthogonal

/-! ### The boundary of the orbit space -/

section OrbitSpace

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Nonprincipal orbits are the boundary of the orbit space** (Bredon, *Introduction to Compact
Transformation Groups*, p. 205). Let a compact Lie group `G` act locally smoothly on a Hausdorff
space `X` with preconnected orbit space, and let the points of `X/G` with a neighbourhood
homeomorphic to `ℝ` be dense. Then `G(x)` is a boundary point of the `1`-manifold with boundary
`X/G` iff it is not a principal orbit. -/
theorem mk_mem_manifoldBoundary_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)]
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) (x : X) :
    Quotient.mk (orbitRel G X) x ∈ manifoldBoundary (orbitRel.Quotient G X) 0 ↔
      ¬IsPrincipalOrbit G x := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  obtain ⟨f, hf, hfs⟩ := hS.1.exists_isOpenEmbedding_orbitSpace e he
  have hfx : f (Quotient.mk _ 0) = Quotient.mk _ x := by
    rw [← hx0]
    exact hfs ⟨x, hS.1.mem⟩
  rw [← hfx, mem_manifoldBoundary_iff_of_isOpenEmbedding hf,
    isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS.1 hρ he]
  have hDK := dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf
  by_cases htriv : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)), k • v = v
  · let E := homeomorphOrbitRelQuotientOfTrivial htriv
    have : Nonempty (orbitRel.Quotient (stabilizer G x) (EuclideanSpace ℝ (Fin m))) :=
      ⟨Quotient.mk _ 0⟩
    obtain ⟨q, hq⟩ := hDK.nonempty
    have hqm : IsLocallyEuclideanAt q m := by
      simpa using (isLocallyEuclideanAt_euclideanSpace (E q)).map E.symm.isOpenEmbedding
    have hm : m = 0 + 1 := hqm.eq hq
    have h0 : IsLocallyEuclideanAt (Quotient.mk (orbitRel (stabilizer G x) _)
        (0 : EuclideanSpace ℝ (Fin m))) (0 + 1) :=
      hm ▸ (isLocallyEuclideanAt_euclideanSpace (0 : EuclideanSpace ℝ (Fin m))).map
        E.symm.isOpenEmbedding
    exact iff_of_false h0.notMem_manifoldBoundary (not_not.2 htriv)
  · push Not at htriv
    obtain ⟨k, v, hkv⟩ := htriv
    obtain ⟨-, h, hh⟩ := exists_homeomorph_euclideanHalfSpace_orthogonal ρ
      (isFiniteDimRealLieGroup_stabilizer hG x) hρ hDK k v hkv
    rw [← preimage_manifoldBoundary_of_homeomorph h, mem_preimage,
      mem_manifoldBoundary_euclideanHalfSpace, hh, norm_zero]
    exact iff_of_true rfl fun H => hkv (H k v)

/-- **The orbit space in codimension one** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 204–205). In the setting of `TopComb.mk_mem_manifoldBoundary_iff`, `X/G` is a
`1`-manifold with boundary, and its interior is the set of principal orbits. -/
theorem isManifoldWithBoundaryOfDim_and_mk_mem_manifoldBoundary_iff
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)]
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G X) 0 ∧
      ∀ x : X, Quotient.mk (orbitRel G X) x ∈ manifoldBoundary (orbitRel.Quotient G X) 0 ↔
        ¬IsPrincipalOrbit G x :=
  have := hG.isTopologicalGroup
  ⟨isManifoldWithBoundaryOfDim_orbitSpace_of_dense_one hG hX hD,
    mk_mem_manifoldBoundary_iff hG hX hD⟩

/-- **The four orbit spaces of codimension one** (Bredon, *Introduction to Compact
Transformation Groups*, p. 205, with the classification of `1`-manifolds). Let a compact Lie
group `G` act locally smoothly on a Hausdorff, second countable space `X` with connected orbit
space, and let the points of `X/G` with a neighbourhood homeomorphic to `ℝ` be dense. Then `X/G`
is homeomorphic to `[0, 1]`, with the nonprincipal orbits at the two end points; or to the
circle, with all orbits principal; or to `[0, ∞)`, with the nonprincipal orbits at `0`; or to
`ℝ`, with all orbits principal. -/
theorem orbitSpace_codimOne_cases (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [SecondCountableTopology X]
    [ConnectedSpace (orbitRel.Quotient G X)]
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 1}) :
    (∃ e : orbitRel.Quotient G X ≃ₜ Icc (0 : ℝ) 1, ∀ x : X,
        ¬IsPrincipalOrbit G x ↔
          ((e (Quotient.mk _ x) : ℝ) = 0 ∨ (e (Quotient.mk _ x) : ℝ) = 1)) ∨
      (Nonempty (orbitRel.Quotient G X ≃ₜ Circle) ∧ ∀ x : X, IsPrincipalOrbit G x) ∨
      (∃ e : orbitRel.Quotient G X ≃ₜ Ici (0 : ℝ), ∀ x : X,
        ¬IsPrincipalOrbit G x ↔ (e (Quotient.mk _ x) : ℝ) = 0) ∨
      (Nonempty (orbitRel.Quotient G X ≃ₜ ℝ) ∧ ∀ x : X, IsPrincipalOrbit G x) := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have : SecondCountableTopology (orbitRel.Quotient G X) :=
    MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology
  obtain ⟨hM, hB⟩ := isManifoldWithBoundaryOfDim_and_mk_mem_manifoldBoundary_iff hG hX hD
  have hP : ∀ {B : Set (orbitRel.Quotient G X)}, manifoldBoundary _ 0 = B →
      ∀ x : X, Quotient.mk _ x ∈ B ↔ ¬IsPrincipalOrbit G x := by
    rintro B rfl x
    exact hB x
  rcases classification_oneManifold hM with ⟨e, he⟩ | ⟨hc, h0⟩ | ⟨e, he⟩ | ⟨hc, h0⟩
  · exact Or.inl ⟨e, fun x => (hB x).symm.trans (he _)⟩
  · exact Or.inr (Or.inl ⟨hc, fun x => not_not.1 fun h => (hP h0 x).2 h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, fun x => (hB x).symm.trans (he _)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hc, fun x => not_not.1 fun h => (hP h0 x).2 h⟩))

end OrbitSpace

end TopComb
