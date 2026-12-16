module

public import TopComb.CompactLie.LieBridge
public import PaperLib.Geometry.RealAlgebraic.CompactLieModel

/-!
# Closed subgroups as isotropy groups of orthogonal representations

Theorem 0.5.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): a closed subgroup `H` of a compact Lie group `G` is the isotropy group `G_v` of a vector `v`
in some orthogonal representation `ρ : G →* O(m)`.

The proof embeds `G` in some `O(N)` (`exists_orthogonalHom_injective`, Corollary 0.4.5), realizes
the closed image of `H` as the exact stabilizer of a vector in a polynomial representation of
`O(N)` (Chevalley's theorem, PaperLib's `exists_polynomial_action_stabilizer_eq`) and makes the
resulting representation of `G` orthogonal by Theorem 0.3.5
(`exists_orthogonalHom_of_contRepresentation`), transporting the vector along the change of
coordinates.

* `exists_orthogonalHom_stabilizer_eq_of_hasNoSmallSubgroups`: for a compact group without small
  subgroups;
* `exists_orthogonalHom_stabilizer_eq`: for a compact `IsFiniteDimRealLieGroup`;
* `exists_orthogonalHom_stabilizer_eq_of_lieGroup`: for a compact group with a smooth structure
  `LieGroup I ∞ G` on a finite-dimensional model.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace TopComb

section Property

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G]

/-- **Isotropy groups without small subgroups**: a closed subgroup `H` of a compact group without
small subgroups is the isotropy group `{g | ρ g v = v}` of a vector `v ∈ ℝᵐ` for some continuous
homomorphism `ρ : G →* O(m)`. -/
theorem exists_orthogonalHom_stabilizer_eq_of_hasNoSmallSubgroups
    (hG : TopologicalGroup.HasNoSmallSubgroups G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧
        {g : G | Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v} = H := by
  obtain ⟨N, φ, hφ, hinj⟩ := exists_orthogonalHom_injective hG
  have hK : IsClosed (H.map φ : Set (Matrix.orthogonalGroup (Fin N) ℝ)) := by
    rw [Subgroup.coe_map]
    exact (hH.isCompact.image hφ).isClosed
  obtain ⟨M, P, ρ₀, v₀, hP, hstab⟩ :=
    PaperLib.RealAlgebraic.exists_polynomial_action_stabilizer_eq (H.map φ) hK
  let π : ContRepresentation ℝ G (Fin M → ℝ) := .ofMonoidHom
    { toFun := fun g => LinearMap.toContinuousLinearMap (ρ₀ (φ g))
      map_one' := ContinuousLinearMap.ext fun v => by simp
      map_mul' := fun g h => ContinuousLinearMap.ext fun v => by simp }
  have hπapp : ∀ g v, π g v = ρ₀ (φ g) v := fun _ _ => rfl
  have hcoords : Continuous (_root_.RealAlgebraic.matrixRealCoords N) :=
    (_root_.RealAlgebraic.matrixRealCoords N).toLinearMap.continuous_of_finiteDimensional
  have hπ : Continuous π := by
    refine continuous_clm_apply.mpr fun v => continuous_pi fun i => ?_
    simp only [hπapp, hP]
    refine continuous_finsetSum _ fun j _ => (Continuous.mul ?_ continuous_const)
    exact (MvPolynomial.continuous_eval _).comp
      (hcoords.comp (continuous_subtype_val.comp hφ))
  obtain ⟨e, ψ, hψ, hψπ⟩ := exists_orthogonalHom_of_contRepresentation π hπ
  refine ⟨_, ψ, e v₀, hψ, Set.ext fun g => ?_⟩
  rw [Set.mem_ofPred_eq, hψπ, e.injective.eq_iff, hπapp, hstab, SetLike.mem_coe,
    Subgroup.mem_map_iff_mem hinj]

/-- **Isotropy groups of compact Lie groups**: a closed subgroup `H` of a compact Lie group `G`
(PaperLib's `IsFiniteDimRealLieGroup`) is the isotropy group `{g | ρ g v = v}` of a vector
`v ∈ ℝᵐ` for some continuous homomorphism `ρ : G →* O(m)`. See Bredon, *Introduction to Compact
Transformation Groups*, Theorem 0.5.2 (p. 24). -/
theorem exists_orthogonalHom_stabilizer_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧
        {g : G | Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v} = H :=
  exists_orthogonalHom_stabilizer_eq_of_hasNoSmallSubgroups hG.hasNoSmallSubgroups H hH

end Property

/-- **Isotropy groups of compact Lie groups, smooth structure form**: for a compact group `G` with
a smooth Lie group structure `LieGroup I ∞ G` modelled on a finite-dimensional real space, a closed
subgroup `K` is the isotropy group `{g | ρ g v = v}` of a vector `v ∈ ℝᵐ` for some continuous
homomorphism `ρ : G →* O(m)`. -/
theorem exists_orthogonalHom_stabilizer_eq_of_lieGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧
        {g : G | Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v} = K :=
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exists_orthogonalHom_stabilizer_eq (isFiniteDimRealLieGroup_of_lieGroup I G) K hK

end TopComb
