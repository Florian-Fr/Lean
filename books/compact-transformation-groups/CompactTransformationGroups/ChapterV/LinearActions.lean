module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ContractibleManifolds.CircleActions
public import TopComb.TransformationGroups.ContractibleManifolds.Embedding
public import TopComb.TransformationGroups.InfiniteSphereJoinAction

/-!
# Corollaries V.2.2 and V.2.3

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972):
Corollary V.2.2 (p. 232) and Corollary V.2.3 (p. 233), on locally smooth actions on homotopy spheres
with fixed point set of complementary dimension, and the two facts on contractible manifolds with
boundary stated before Corollary V.2.2 (p. 232).

Encodings.

* A homotopy `n`-sphere is a compact Hausdorff space `M` with charts to `ℝⁿ` and a countable base,
  homotopy equivalent to `Sⁿ`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`.
* As in `CompactTransformationGroups/ChapterV/CWType.lean`, `H` is a principal isotropy group,
  `d = dim G/H` with `d + 1 ≤ n`, and "`dim M^G = n - d - 1`" is read as: some point of `M^G` has a
  neighbourhood in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`. The value `n - d - 1 = 0` is included.
* "The action is equivalent to an orthogonal action" is `TopComb.IsOrthogonalAction G M n`: there
  are a continuous homomorphism `σ : G → O(n + 1)` and a homeomorphism `F` of `M` onto `Sⁿ` with
  `F(g x) = σ(g) F(x)`.
* A compact `(m + 1)`-manifold with boundary is a compact Hausdorff space `X` with
  `TopComb.IsManifoldWithBoundaryOfDim X m`, and its boundary is `TopComb.manifoldBoundary X m`.
* In Corollary V.2.3 the circle is `Circle`, the unit circle of `ℂ`. The action is a locally smooth
  one, as in the rest of the section. "Rotations in the first two coordinates" is the action of `z`
  by `x₀ + i x₁ ↦ zᵏ (x₀ + i x₁)` for some `k ≥ 1`, and `k = 1` if the action is effective.

* The contractible manifolds with boundary: `remark_V_2_ball`, `remark_V_2_boundary`.
* Corollary V.2.2: `corollary_V_2_2`, `corollary_V_2_2_simplyConnected`,
  `corollary_V_2_2_embedding`.
* Corollary V.2.3: `corollary_V_2_3`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Metric TopComb TauCeti

open scoped ContDiff ContinuousMap

namespace CompactTransformationGroups

/-! ### Contractible manifolds bounded by a sphere -/

/-- **Contractible manifolds bounded by a sphere** (Bredon, *Introduction to Compact Transformation
Groups*, p. 232). A compact contractible `k`-manifold with boundary homeomorphic to `Sᵏ⁻¹` is
homeomorphic to the ball `Dᵏ`, for `k = m + 1 ≠ 3, 4`. -/
theorem remark_V_2_ball {m : ℕ} (h₃ : m + 1 ≠ 3) (h₄ : m + 1 ≠ 4) {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ContractibleSpace X] (hX : IsManifoldWithBoundaryOfDim X m)
    (e : manifoldBoundary X m ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  hX.nonempty_homeomorph_closedBall (by omega) (by omega) e

/-- **The boundary of a contractible manifold** (Bredon, *Introduction to Compact Transformation
Groups*, p. 232). The boundary of a compact contractible `k`-manifold, `k = m + 1 > 5`, is
homeomorphic to `Sᵏ⁻¹` if and only if it is simply connected. -/
theorem remark_V_2_boundary {m : ℕ} (hm : 5 < m + 1) {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ContractibleSpace X] (hX : IsManifoldWithBoundaryOfDim X m) :
    Nonempty (manifoldBoundary X m ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ↔
      SimplyConnectedSpace (manifoldBoundary X m) :=
  hX.nonempty_homeomorph_sphere_iff (by omega)

section HomotopySphere

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
  (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
include hS

/-- A homotopy sphere is a cohomology sphere. -/
theorem isIntCohomologySphere_of_homotopySphere : Cech.IsIntCohomologySphere M n := by
  obtain ⟨e⟩ := hS
  exact .of_homotopyEquiv e (Cech.isIntCohomologySphere_euclideanSphere n)

omit [T2Space M] [CompactSpace M] in
/-- A homotopy sphere of dimension at least two is simply connected. -/
theorem simplyConnectedSpace_of_homotopySphere (hn : 2 ≤ n) : SimplyConnectedSpace M := by
  obtain ⟨e⟩ := hS
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  exact e.simplyConnectedSpace

end HomotopySphere

section ComplementaryDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hm : Type*} [TopologicalSpace Hm] (I : ModelWithCorners ℝ E Hm)
  {G : Type} [TopologicalSpace G] [ChartedSpace Hm G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) {H : Subgroup G}
  (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
  (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
    IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) (n - d - 1))
include I hM hS hH hd hF

/-- **Corollary V.2.2, the first assertion** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary V.2.2, p. 232). Let the compact Lie group `G` act locally smoothly on the
homotopy `n`-sphere `M` with principal orbits of dimension `d`, and suppose that
`dim M^G = n - d - 1 ≠ 2, 3`. Then the action is equivalent to an orthogonal action if and only if
`M^G` is homeomorphic to `Sⁿ⁻ᵈ⁻¹`. -/
theorem corollary_V_2_2 (hdn : d + 1 ≤ n) (h₂ : n - d - 1 ≠ 2) (h₃ : n - d - 1 ≠ 3) :
    IsOrthogonalAction G M n ↔
      Nonempty (fixedPoints G M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n - d - 1 + 1))) 1) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  refine ⟨fun h => h.fixedPoints_homeomorph_sphere hloc, fun he => ?_⟩
  have hS' := isIntCohomologySphere_of_homotopySphere hS
  rcases Nat.eq_zero_or_pos (n - d - 1) with h₀ | h₀
  · obtain rfl : n = d + 1 := by omega
    rw [h₀] at hloc
    exact isOrthogonalAction_of_isolated_fixedPoint hG hM Cech.isLocallyEuclidean_of_chartedSpace
      hS' hH hd hx₀ hloc
  · have := simplyConnectedSpace_of_homotopySphere hS (by omega)
    obtain ⟨ρ, hρ, h⟩ := isComplementaryAction_of_complementaryDimension hG hM hS' hH hd h₀ hx₀ hloc
    have h₁ := (h.isOrthogonalAction_iff hG h₀.ne' h₂ h₃ hρ).2 he
    rwa [show n - d - 1 + d + 1 = n by omega] at h₁

/-- **Corollary V.2.2, the second assertion** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary V.2.2, p. 232). Let the compact Lie group `G` act locally smoothly on the
homotopy `n`-sphere `M` with principal orbits of dimension `d` and `dim M^G = n - d - 1 ≥ 5`. Then
`M^G` is homeomorphic to `Sⁿ⁻ᵈ⁻¹` if and only if it is simply connected. -/
theorem corollary_V_2_2_simplyConnected (hdn : 5 ≤ n - d - 1) :
    Nonempty (fixedPoints G M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n - d - 1 + 1))) 1) ↔
      SimplyConnectedSpace (fixedPoints G M) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  have := simplyConnectedSpace_of_homotopySphere hS (by omega)
  obtain ⟨ρ, -, h⟩ := isComplementaryAction_of_complementaryDimension hG hM
    (isIntCohomologySphere_of_homotopySphere hS) hH hd (by omega) hx₀ hloc
  exact h.nonempty_fixedPoints_homeomorph_sphere_iff hG hdn

/-- **Corollary V.2.2, the last assertion** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary V.2.2, p. 232). Let the compact Lie group `G` act locally smoothly on the
homotopy `n`-sphere `M` with principal orbits of dimension `d` and `dim M^G = n - d - 1`. If
`n - d ≥ 5`, then the action embeds in an orthogonal action of `G` on `Sⁿ⁺¹`: there are a continuous
homomorphism `σ : G → O(n + 2)` and an embedding `j : M → Sⁿ⁺¹` with `j(g x) = σ(g) j(x)`. -/
theorem corollary_V_2_2_embedding (hdn : 5 ≤ n - d) :
    ∃ σ : G →* Matrix.orthogonalGroup (Fin (n + 1 + 1)) ℝ, Continuous σ ∧
      ∃ j : M → sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1, IsEmbedding j ∧
        ∀ (g : G) (x : M), (j (g • x) : EuclideanSpace ℝ (Fin (n + 1 + 1))) =
          orthogonalOp σ g (j x) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  have := simplyConnectedSpace_of_homotopySphere hS (by omega)
  obtain ⟨ρ, hρ, h⟩ := isComplementaryAction_of_complementaryDimension hG hM
    (isIntCohomologySphere_of_homotopySphere hS) hH hd (by omega) hx₀ hloc
  have h₁ := h.exists_isEmbedding hG hρ (by omega)
  rwa [show n - d - 1 + d + 1 = n by omega] at h₁

end ComplementaryDimension

/-- **Corollary V.2.3** (Bredon, *Introduction to Compact Transformation Groups*, Corollary V.2.3,
p. 233). Let the circle act locally smoothly on a homotopy `n`-sphere `M` with `n ≥ 2` and
`n ≠ 4, 5`, and suppose that `M^{S¹}` is homeomorphic to `Sⁿ⁻²`. Then `M` is homeomorphic to
`Sⁿ ⊂ ℝⁿ⁺¹`, and the action is equivalent to the orthogonal action by rotations in the first two
coordinates: there are `k ≥ 1` and a homeomorphism `F : M → Sⁿ` such that `F(z x)` is obtained from
`F(x)` by multiplying `F(x)₀ + i F(x)₁` by `zᵏ`. If the action is effective, then `k = 1`. -/
theorem corollary_V_2_3 {n : ℕ} (hn : 2 ≤ n) (h₄ : n ≠ 4) (h₅ : n ≠ 5) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [MulAction Circle M] [ContinuousSMul Circle M]
    (hM : IsLocallySmooth Circle M)
    (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hF : Nonempty (fixedPoints Circle M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n - 2 + 1))) 1)) :
    ∃ k : ℕ, 0 < k ∧ (FaithfulSMul Circle M → k = 1) ∧
      ∃ F : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ (z : Circle) (x : M),
        ((F (z • x)).1 0 : ℂ) + (F (z • x)).1 ⟨1, by omega⟩ * Complex.I =
            (z : ℂ) ^ k * ((F x).1 0 + (F x).1 ⟨1, by omega⟩ * Complex.I) ∧
          ∀ i : Fin (n + 1), 2 ≤ (i : ℕ) → (F (z • x)).1 i = (F x).1 i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨e⟩ := hF
  have := simplyConnectedSpace_of_homotopySphere hS hn
  exact exists_circle_rotation_homeomorph (by omega) (by omega) hM
    (isIntCohomologySphere_of_homotopySphere hS) e

end CompactTransformationGroups
