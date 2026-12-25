module

public import TopComb.Dimension.Sphere
public import TopComb.EquivariantRetracts.StrataExtension.StratumDimension
public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.TransformationGroups.ComparisonLocallyConnected.FixedSets
public import TopComb.TransformationGroups.LocallyConnectedExtension
public import TopComb.TransformationGroups.WeylDimension

/-!
# Extension of equivariant maps to unit spheres for compact Lie groups

Let a compact Lie group `G` act on a metrizable space `M` and by linear isometries on `V`, let `S`
be the unit sphere of `V`, and let `A` be a closed invariant subset of `M` such that `M ∖ A` has
finitely many orbit types.

* `TopComb.OrbitDegree.exists_equivariant_extension_unitSphere_of_lie`: if
  `dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of the points outside `A`, every
  equivariant map from `A` to `S` extends to `M`. The points of type `G/H` have an image of
  dimension at most `dim S^H` in the orbit space `M/G`, and `S^H` is a sphere.

A. Kushkuley, Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.5(a)
(1996).
-/

@[expose] public section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M V : Type} [TopologicalSpace M] [MetrizableSpace M] [MulAction G M] [ContinuousSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]

omit [CompactSpace G] [MetrizableSpace M] [ContinuousSMul G M] in
/-- If the dimension of `M^H` is at most `dim S^H + dim W(H)` for the isotropy group `H` of a point,
then `S^H` is not empty. -/
theorem finrank_pos_of_coveringDim_le_add
    (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x) {x : M}
    (hd : coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (NormalizerQuotient (stabilizer G x))) :
    0 < finrank ℝ (fixedVec ρ (stabilizer G x)) := by
  by_contra h
  have h₁ : ¬ ((0 : ℕ) : WithBot ℕ∞) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) := fun h₂ =>
    h ((le_coveringDim_fixedSphere_iff (n := 0) hρ).mp h₂)
  have h₂ : coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) = ⊥ := by
    generalize coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) = c at h₁
    induction c with
    | bot => rfl
    | coe c => exact (h₁ (WithBot.coe_le_coe.mpr bot_le)).elim
  have : Nonempty (fixedSubMulAction (stabilizer G x) M) := ⟨⟨x, fun _ h => h⟩⟩
  rw [h₂, WithBot.bot_add] at hd
  exact (WithBot.coe_ne_bot (a := (0 : ℕ∞))) (le_bot_iff.mp
    ((coveringDim_nonneg_of_nonempty _).trans hd))

/-- **Extension of equivariant maps to unit spheres** (Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps*, Theorem 5.5(a), 1996). Let the compact Lie group `G` act on the
metrizable space `M`, let `A` be a closed invariant subset such that `M ∖ A` has finitely many orbit
types, and let `S` be the unit sphere of an orthogonal representation. If
`dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of the points outside `A`, every
equivariant map `A → S` extends to an equivariant map `M → S`. -/
theorem exists_equivariant_extension_unitSphere_of_lie
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ContinuousSMul G (sphere (0 : V) 1)]
    (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    {A : Set M} (hAc : IsClosed A) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hfin : (orbitTypeOf G '' Aᶜ).Finite)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (NormalizerQuotient (stabilizer G x)))
    (f : C(A, sphere (0 : V) 1))
    (hf : ∀ (g : G) (a : A), f ⟨g • (a : M), hA g a a.2⟩ = g • f a) :
    ∃ F : C(M, sphere (0 : V) 1), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  have := hG.isTopologicalGroup
  refine exists_equivariant_extension_of_isLocallyConnBelow hG hAc hA hfin ?_ f hf
  rintro H ⟨x, hx, rfl⟩
  have h₀ := finrank_pos_of_coveringDim_le_add hρ (hd x hx)
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ (fixedVec ρ (stabilizer G x)) = n + 1 :=
    ⟨_, (Nat.sub_add_cancel h₀).symm⟩
  let e := fixedSphereEquiv hρ (stabilizer G x)
  have hc : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  refine ⟨n, (IsEmbedding.inclusion (image_mono sdiff_subset)).hasCoveringDimLE
    (hasCoveringDimLE_quotientPointsOfType_of_fixed_le (X := M) hG hc ?_), ?_, ?_⟩
  · rw [← coveringDim_fixedSphere hρ hn]
    exact hd x hx
  · exact LocallyConnectedComparison.isLocallyConnBelow_of_isENR (IsENR.of_homeomorph
      (Or.inr (isEuclideanNeighborhoodRetract_sphere _ h₀)) e.symm) n
  · exact (IsConnBelow.homeomorph_iff e _).mpr (isConnBelow_sphere_of_finrank (by omega))

end TopComb.OrbitDegree
