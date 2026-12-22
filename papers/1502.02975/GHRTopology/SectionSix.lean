module

public import GHRTopology.EquivariantMaps
public import TopComb.MassPartition.FreeCohomology
public import TopComb.MassPartition.FreeMapsHigher
public import TopComb.MassPartition.FreeNonvanishing

@[expose] public section

/-!
# Section 6. Equivariant maps from cohomological dimension

In Theorem 6.3 the obstruction on the boundary of a simplex takes values in a homotopy group of
the sphere. Positive determinants imply that the action on these groups is trivial. Lemma 6.4
and the change of coefficients give the vanishing of the obstruction groups in every degree
at least `dim W`.

The claim in the proof of Theorem 6.1 identifies the greatest degree of nonzero integral
singular cohomology of the free configuration space. A compact manifold of tangent tuples is
a retract and has nonzero cohomology in this degree. Above it, vanishing follows from duality.

In Theorem 6.1 the inequality `dk + 4 − k ≤ (2^k − 1)j + 2` places the cohomological dimension
bound `(d − 1)k + 1` for the free configuration space strictly below `dim U_k^{⊕j}`.
-/

noncomputable section

open TopComb TopComb.Smith

namespace GHRTopology

/-- **Theorem 6.3** of arXiv:1502.02975. Let a finite group `G` act freely and regularly on a
finite simplicial complex `X = |K|`, and orthogonally on `W`. Suppose `2 ≤ cohdim X < dim W`.
When `dim X ≥ dim W`, suppose every element acts with positive determinant on `W`, so it acts
trivially on the homotopy groups of `S(W)`. Then there is a `G`-equivariant map `X → S(W)`. -/
theorem theorem_6_3_general {G : Type*} [Group G] [Fintype G] {ι : Type} [LinearOrder ι] [Fintype ι]
    [MulAction G ι] (K : AbstractSimplicialComplex ι) [IsRegularAction K G]
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : G →* (W ≃ₗᵢ[ℝ] W))
    (hi : (∃ i, 2 ≤ i ∧ Nontrivial (cohomInt K i)) ∧
      ∀ i, Module.finrank ℝ W ≤ i → Subsingleton (cohomInt K i))
    (hii : (∃ s ∈ K, Module.finrank ℝ W + 1 ≤ s.card) →
      ∀ g, 0 < LinearMap.det ((ρ g).toLinearEquiv : W →ₗ[ℝ] W)) :
    ∃ f : (ι → ℝ) → W, ContinuousOn f (Realization (TopObstruction.faceSet K)) ∧
      Set.MapsTo f (Realization (TopObstruction.faceSet K)) (Metric.sphere 0 1) ∧
      ∀ (g : G), ∀ p ∈ Realization (TopObstruction.faceSet K),
        f (AKS.pAct g p) = ρ g (f p) := by
  classical
  let _ : LinearOrder (MulAction.orbitRel.Quotient G ι) := orbitQuotientLinearOrder G ι
  obtain ⟨⟨i₀, hi₀, hnt⟩, hvan⟩ := hi
  have hw : 3 ≤ Module.finrank ℝ W := by
    by_contra h
    exact not_subsingleton _ (hvan i₀ (by omega))
  have hq := lemma_6_4 (G := G) K (Module.finrank ℝ W - 1) (fun i hi => hvan i (by omega))
  obtain ⟨f, hfc, hf0, hfe⟩ := TopObstruction.exists_equivariant_ne_zero_of_subsingleton_ge
    K hfree hw (orthogonalRep ρ) (fun h g => hii h g) (fun i hi => hq i (by omega))
  have hn : ∀ p ∈ Realization (TopObstruction.faceSet K), ‖f p‖ ≠ 0 :=
    fun p hp => norm_ne_zero_iff.mpr (hf0 p hp)
  refine ⟨fun p => ‖f p‖⁻¹ • f p, (hfc.norm.inv₀ hn).smul hfc, fun p hp => ?_, fun g p hp => ?_⟩
  · simp [norm_smul, inv_mul_cancel₀ (hn p hp)]
  · change ‖f (AKS.pAct g p)‖⁻¹ • f (AKS.pAct g p) = ρ g (‖f p‖⁻¹ • f p)
    rw [hfe g p hp]
    change ‖ρ g (f p)‖⁻¹ • ρ g (f p) = ρ g (‖f p‖⁻¹ • f p)
    rw [LinearIsometryEquiv.norm_map, map_smul]

attribute [local instance 1500] ModuleCat.instLinear

/-- **Claim in Section 6** of arXiv:1502.02975. For `d ≥ k ≥ 3`, the greatest degree of nonzero
integral singular cohomology of `Z_{d,k}` is `(d − 1)k + 1`. -/
theorem claim_cohdim {d k : ℕ} (hdk : k ≤ d) (hk : 3 ≤ k) :
    IsGreatest {i : ℕ | Nontrivial ((TopCat.of (MassPartition.freeOpens d k)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) i)} ((d - 1) * k + 1) := by
  refine ⟨MassPartition.nontrivial_cohomology_freeOpens (by omega) (by omega), ?_⟩
  intro i hi
  apply le_of_not_gt
  intro h
  have := MassPartition.subsingleton_cohomology_freeOpens_of_lt (by omega : 2 ≤ d)
    (by omega : 2 ≤ k) (by omega) (ModuleCat.of ℤ ℤ) h
  exact not_nontrivial _ hi

/-- **Theorem 6.1** of arXiv:1502.02975. Let `d ≥ k ≥ 3` and
`(2^k − 1) j + 2 ≥ max {dk, dk + 4 − k}`. Then there is a `W_k`-equivariant map
`Z_{d,k} → S(U_k^{⊕j})` continuous on `Z_{d,k}`. -/
theorem theorem_6_1 {d k j : ℕ} (hdk : k ≤ d) (hk : 3 ≤ k)
    (hj : max (d * k) (d * k + 4 - k) ≤ (2 ^ k - 1) * j + 2) :
    ∃ f : (Fin k → TopComb.Examples.Sphere d) → TopComb.SphereDegree.testSpace j k,
      ContinuousOn f (TopComb.MassPartition.freeConfig d k) ∧
      Set.MapsTo f (TopComb.MassPartition.freeConfig d k) (Metric.sphere 0 1) ∧
      ∀ g, ∀ x ∈ TopComb.MassPartition.freeConfig d k,
        f (TopComb.MassPartition.wkAct g x) = TopComb.MassPartition.wkTest j k g (f x) := by
  apply MassPartition.exists_wkMap_of_cohdim_lt (by omega) hk (by omega)
  rw [Nat.sub_mul, one_mul]
  have : k ≤ d * k := Nat.le_mul_of_pos_left k (by omega)
  omega

end GHRTopology
