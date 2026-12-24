module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.SmoothApproximation.DiskBundleTranslation
public import TopComb.TransformationGroups.SmoothApproximation.SmoothHomotopy

/-!
# Smooth actions: equivariant embeddings and approximation

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section VI.4: Theorem VI.4.1 (p. 315), Theorem VI.4.2 (p. 317) and
Corollary VI.4.3 (p. 319); and Exercise VI.15 (p. 368).

Encodings. A compact Lie group is a compact group with a smooth structure `LieGroup I ∞ G` modelled
without boundary on a finite-dimensional real space, and a smooth action on a smooth manifold `M`
(Hausdorff with a countable base, without boundary) is `ContMDiffSMul I IM ∞ G M`. An orthogonal
action of `G` on `ℝᵐ` is a continuous homomorphism `ρ : G → O(m)`, and `ρ(g) v` is
`TopComb.orthogonalOp ρ g v`. A metric on `N` is a `MetricSpace` structure that induces the topology
of `N`, and the degree of approximation is a positive continuous function `ε` on `M`. A map `φ` is
smooth on a subset `A` of `M` if near every point of `A` a smooth map agrees with `φ` on `A`
(`TopComb.IsSmoothOnSet`). An equivariant homotopy is a `ContinuousMap.Homotopy` all of whose stages
are equivariant.

In Exercise VI.15 `G ×_K Dⁿ` is `TopComb.TwistedProduct K D` for the closed unit disk `D` of `ℝⁿ`,
with the points `[g, w] = TwistedProduct.mk g w`. The point `c k v₀` of `D`, `|c| ≤ 1`, is
`TopComb.diskPoint _ _ k hc`, and `TopComb.conjElement s k` is the element `s⁻¹ k s` of `K`. A map
of `G ×_K Dⁿ` to itself is smooth if near every point it is the restriction of a smooth map of a
neighbourhood in the manifold `G ×_K ℝⁿ` (`TopComb.IsSmoothDiskBundleMap`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb Manifold Module TopologicalSpace TauCeti.MappingCylinder

open scoped ContDiff Manifold

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-! ### Theorem VI.4.1 -/

include I in
/-- **Theorem VI.4.1** (p. 315). Let `G` be a compact Lie group acting smoothly on a manifold `M`.
Let `K` be a compact invariant subspace of `M` and let `N ⊇ K` be an open invariant neighborhood of
`K`. Then there exists an orthogonal action of `G` on some euclidean space `ℝᵐ` and a smooth
equivariant map `θ : M → ℝᵐ` which is an embedding (in the smooth sense) on a neighborhood of `K`
and is zero outside `N`. -/
theorem theorem_VI_4_1 {K N : Set M} (hK : IsCompact K) (hKi : ∀ (g : G), ∀ x ∈ K, g • x ∈ K)
    (hN : IsOpen N) (hNi : ∀ (g : G), ∀ x ∈ N, g • x ∈ N) (hKN : K ⊆ N) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (θ : M → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ θ ∧
      (∀ (g : G) x, θ (g • x) = orthogonalOp ρ g (θ x)) ∧ (∀ x ∉ N, θ x = 0) ∧
      ∃ U : Opens M, K ⊆ U ∧ (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
        IsSmoothEmbedding IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ fun x : U ↦ θ x :=
  exists_equivariant_embedding_near_compact I IM hK hKi hN hNi hKN

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN) [IN.Boundaryless]

/-! ### Theorem VI.4.2 -/

section Metric

variable {N : Type*} [MetricSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [SecondCountableTopology N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]

include I IM IN in
/-- **Theorem VI.4.2** (p. 317). Let `G` be a compact Lie group acting smoothly on the manifolds `M`
and `N`. Let `φ : M → N` be an equivariant map that is smooth on the closed invariant set `A ⊆ M`.
Then `φ` can be approximated by a smooth equivariant map `ψ : M → N` that is equivariantly homotopic
to `φ` by a homotopy approximating the constant homotopy: for a given metric on `N` and a given
positive function `ε` on `M`, `dist(H_t(x), φ(x)) < ε(x)` for all `t` and `x`, in particular
`dist(ψ(x), φ(x)) < ε(x)`. The map `ψ` coincides with `φ` on `A` and the homotopy is constant there.
For `A = ∅` there is no condition on `φ`. -/
theorem theorem_VI_4_2 (φ : C(M, N)) (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) {A : Set M}
    (hA : IsClosed A) (hAi : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (hφA : IsSmoothOnSet IM IN A φ)
    {ε : M → ℝ} (hε : Continuous ε) (hε0 : ∀ x, 0 < ε x) :
    ∃ (ψ : C(M, N)) (H : φ.Homotopy ψ), ContMDiff IM IN ∞ ψ ∧
      (∀ (g : G) x, ψ (g • x) = g • ψ x) ∧ (∀ x, dist (ψ x) (φ x) < ε x) ∧ EqOn ψ φ A ∧
      (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧
      (∀ t x, dist (H (t, x)) (φ x) < ε x) ∧ ∀ t, ∀ x ∈ A, H (t, x) = φ x := by
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  obtain ⟨ψ, H, hψ, hH1, hH2, hH3⟩ :=
    exists_equivariant_homotopy_contMDiff_dist_lt I IM IN hφ hA hAi hφA hε hε0
  refine ⟨ψ, H, hψ, fun g x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, hH1, hH2, hH3⟩
  · rw [← H.apply_one, ← H.apply_one, hH1]
  · rw [← H.apply_one]
    exact hH2 1 x
  · rw [← H.apply_one]
    exact hH3 1 x hx

end Metric

/-! ### Corollary VI.4.3 -/

variable {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]

include I IM IN in
/-- **Corollary VI.4.3** (p. 319). Let `G`, `M`, `N` be as in Theorem VI.4.2. Then any equivariant
map `M → N` is equivariantly homotopic to a smooth equivariant map. Moreover, if two smooth
equivariant maps `M → N` are equivariantly homotopic, then they are so by an equivariant homotopy
that is smooth on the manifold with boundary `[0, 1] × M`. -/
theorem corollary_VI_4_3 :
    (∀ φ : C(M, N), (∀ (g : G) x, φ (g • x) = g • φ x) →
      ∃ (ψ : C(M, N)) (H : φ.Homotopy ψ), ContMDiff IM IN ∞ ψ ∧
        ∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧
    ∀ φ₀ φ₁ : C(M, N), ContMDiff IM IN ∞ φ₀ → ContMDiff IM IN ∞ φ₁ →
      ∀ h : φ₀.Homotopy φ₁, (∀ (g : G) t x, h (t, g • x) = g • h (t, x)) →
        ∃ H : φ₀.Homotopy φ₁, ContMDiff ((𝓡∂ 1).prod IM) IN ∞ H ∧
          ∀ (g : G) t x, H (t, g • x) = g • H (t, x) := by
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  exact ⟨exists_equivariant_homotopy_contMDiff I IM IN, fun _ _ h₀ h₁ h hh ↦
    exists_contMDiff_equivariant_homotopy I IM IN h₀ h₁ h hh⟩

/-! ### Exercise VI.15 -/

include I in
/-- **Exercise VI.15** (p. 368). Let `G ⊇ K` be compact Lie groups and let `K` act orthogonally on
`ℝⁿ` and transitively on `Sⁿ⁻¹`. Let `v₀ ∈ Sⁿ⁻¹` and put `H = K_{v₀}`. If `π : G/H → G/K` is the
projection, the mapping cylinder `M_π` is equivalent to `G ×_K Dⁿ` as a `G`-space, by a map `Θ` with
`Θ[t, g H] = [g, (1 - t) v₀]`. Every point of `G ×_K Dⁿ` has the form `[g, v]` with `v ∈ ℝ v₀`. For
`s ∈ N(H) ∩ N(K)` let `R` be the map of `G ×_K Dⁿ` that corresponds to the right translation
`[t, g H] ↦ [t, g s H]` of `M_π`. It is a homeomorphism with `R[g, v] = [g s, v]` for `v ∈ ℝ v₀`,
and it maps the fibre `Dⁿ` over `g K` to that over `g s K` by `k v ↦ s⁻¹ k s v`, `v ∈ ℝ v₀`. It is
smooth exactly when the map `k v₀ ↦ s⁻¹ k s v₀` of `Sⁿ⁻¹ → Sⁿ⁻¹` is orthogonal. -/
theorem exercise_VI_15 {K H : Subgroup G} (hK : IsClosed (K : Set G))
    (hHK : H ≤ K) {n : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ)
    (htrans : ∀ u w : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ‖w‖ = 1 →
      ∃ k : K, orthogonalOp ρ k u = w)
    {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : ‖v₀‖ = 1)
    (hH : ∀ k : K, orthogonalOp ρ k v₀ = v₀ ↔ (k : G) ∈ H) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orthogonalDistribMulAction ρ
    ∃ Θ : EquivariantHomeomorph G (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap)
        (TwistedProduct K (closedBallSubMulAction (norm_orthogonalMulAction_smul ρ) 1)),
      (∀ (t : unitInterval) (g : G),
        Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H))) =
          TwistedProduct.mk g (diskRay (norm_orthogonalMulAction_smul ρ) hv₀ t)) ∧
      (∀ z : TwistedProduct K (closedBallSubMulAction (norm_orthogonalMulAction_smul ρ) 1),
        ∃ (g : G) (c : ℝ) (hc : |c| ≤ 1),
          z = TwistedProduct.mk g (diskPoint (norm_orthogonalMulAction_smul ρ) hv₀ 1 hc)) ∧
      ∀ s : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)),
        ∃ R : TwistedProduct K (closedBallSubMulAction (norm_orthogonalMulAction_smul ρ) 1) ≃ₜ
            TwistedProduct K (closedBallSubMulAction (norm_orthogonalMulAction_smul ρ) 1),
          (∀ (t : unitInterval) (g : G),
            R (Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H)))) =
              Θ (mkCyl (cosetProjection hHK).toContinuousMap (t, ((g * s : G) : G ⧸ H)))) ∧
          (∀ (g : G) (c : ℝ) (hc : |c| ≤ 1),
            R (TwistedProduct.mk g (diskPoint (norm_orthogonalMulAction_smul ρ) hv₀ 1 hc)) =
              TwistedProduct.mk (g * s)
                (diskPoint (norm_orthogonalMulAction_smul ρ) hv₀ 1 hc)) ∧
          (∀ (g : G) (k : K) (c : ℝ) (hc : |c| ≤ 1),
            R (TwistedProduct.mk g (diskPoint (norm_orthogonalMulAction_smul ρ) hv₀ k hc)) =
              TwistedProduct.mk (g * s)
                (diskPoint (norm_orthogonalMulAction_smul ρ) hv₀ (conjElement s k) hc)) ∧
          (IsSmoothDiskBundleMap I hK ρ hρ R ↔
            ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ k : K,
              T (orthogonalOp ρ k v₀) = orthogonalOp ρ (conjElement s k) v₀) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have htr (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) : ∃ k : K, k • v₀ = u :=
    htrans v₀ u hv₀ hu
  have hHc : IsClosed (H : Set G) := by
    have h1 : IsClosed {k : K | orthogonalOp ρ k v₀ = v₀} :=
      isClosed_eq ((continuous_orthogonalOp ρ hρ).clm_apply continuous_const) continuous_const
    have h2 : (H : Set G) = Subtype.val '' {k : K | orthogonalOp ρ k v₀ = v₀} := by
      ext h
      exact ⟨fun hh ↦ ⟨⟨h, hHK hh⟩, (hH _).2 hh, rfl⟩, fun ⟨k, hk, hkh⟩ ↦ hkh ▸ (hH k).1 hk⟩
    rw [h2]
    exact hK.isClosedMap_subtype_val _ h1
  have hnorm := norm_orthogonalMulAction_smul ρ
  obtain ⟨Θ, h1, -, h2⟩ := exists_diskTranslation_homeomorph hnorm hv₀ hH htr hHK hHc hK
  refine ⟨Θ, h1, exists_eq_mk_diskPoint_one hnorm hv₀ htr, fun s ↦
    ⟨(h2 s).1.homeomorph _, (h2 s).2, fun g c hc ↦ ?_,
      fun g k c hc ↦ diskTranslation_mk_smul s hnorm hv₀ hH htr hHK hHc g k hc,
      isSmoothDiskBundleMap_diskTranslation_iff I hK ρ hρ hv₀ hH htr hHK hHc s⟩⟩
  have h := diskTranslation_mk_smul s hnorm hv₀ hH htr hHK hHc g 1 hc
  rwa [conjElement_one] at h

end CompactTransformationGroups
