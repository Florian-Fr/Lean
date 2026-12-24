module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ExercisesIVCircle
public import TopComb.TransformationGroups.ExercisesIVComponents
public import TopComb.TransformationGroups.LocallySmooth

/-!
# Chapter IV: exercises

Bredon, *Introduction to Compact Transformation Groups*, pp. 222–223.

* Exercise IV.3: `exercise_IV_3`.
* Exercise IV.6: `exercise_IV_6`.

Encodings. In Exercise IV.3 the circle is the unit sphere `S¹` of `ℝ² = EuclideanSpace ℝ (Fin 2)`,
on which the finite group `G` acts continuously and locally smoothly (`TopComb.IsLocallySmooth`).
"Equivalent to an orthogonal action" is: there are a continuous `ρ : G →* O(2)` and a
homeomorphism `e : S¹ ≅ S¹` with `e (g x) = ρ(g) e(x)`, so that the action is equivalent to the
restriction to `S¹` of the orthogonal action `orthogonalOp ρ` of `G` on `ℝ²`. "`G` is cyclic or
dihedral" is stated for effective actions (`FaithfulSMul`), as `IsCyclic G` or `G ≅ D_k` for
Mathlib's dihedral group `DihedralGroup k` of order `2k`. Local smoothness is not used.

In Exercise IV.6, `M` is a connected topological `n`-manifold: a connected Hausdorff, second
countable space with charts to `ℝⁿ`. A compact Lie group is a compact group with a smooth
structure `LieGroup I ∞ G` modelled on a finite-dimensional real space. As in Theorem IV.10.4
(`theorem_IV_10_4`), "orientable" is the Čech orientability `TopComb.Cech.IsOrientable ℤ n M`
and "of finite type" is the Čech form `TopComb.Cech.IsFiniteType M` (each `Ȟⁱ(M⁺, ∞; ℤ)` finitely
generated). `B ∪ E` is the set of points on singular or exceptional orbits; "`K` touches each
component" means that `K` meets `connectedComponentIn (B ∪ E) x` for every `x ∈ B ∪ E`, and the
components are the sets `connectedComponentIn (B ∪ E) x`, `x ∈ B ∪ E`.
-/

@[expose] public section

open Set MulAction TopComb

open scoped ContDiff

namespace CompactTransformationGroups

/-- **Exercise IV.3** (p. 222). If `G` is a finite group acting locally smoothly on `S¹`, then
the action is equivalent to an orthogonal action (and, in particular, `G` is either cyclic or
dihedral, when the action is effective). -/
theorem exercise_IV_3 {G : Type*} [Group G] [Finite G] [TopologicalSpace G]
    [MulAction G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)]
    [ContinuousSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)]
    (_hM : IsLocallySmooth G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    (∃ ρ : G →* Matrix.orthogonalGroup (Fin 2) ℝ, Continuous ρ ∧
      ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ (g : G) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
          (e (g • x) : EuclideanSpace ℝ (Fin 2)) = orthogonalOp ρ g (e x)) ∧
    (FaithfulSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      IsCyclic G ∨ ∃ k : ℕ, Nonempty (G ≃* DihedralGroup k)) :=
  ⟨exists_orthogonal_circle (Homeomorph.refl _), fun _ =>
    isCyclic_or_dihedral_of_circle (fun g => continuous_const_smul g) (Homeomorph.refl _)⟩

/-- **Exercise IV.6** (p. 222). Let `G` be a compact Lie group acting locally smoothly on the
connected orientable manifold `M` of finite type. Then there is a compact subset of `M` which
touches each component of the set `B ∪ E` of points on nonprincipal orbits, and hence there are
only finitely many such components. -/
theorem exercise_IV_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G] {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [MulAction G M] [ContinuousSMul G M]
    (hM : IsLocallySmooth G M) (ho : Cech.IsOrientable ℤ n M) (hft : Cech.IsFiniteType M) :
    (∃ K : Set M, IsCompact K ∧ ∀ x ∈ {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x},
      (K ∩
        connectedComponentIn {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x} x).Nonempty) ∧
    ((fun x => connectedComponentIn {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x} x) ''
      {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x}).Finite := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have hMe : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_of_chartedSpace
  have : PreconnectedSpace (orbitRel.Quotient G M) := ⟨by
    have : range (Quotient.mk (orbitRel G M)) = univ :=
      eq_univ_of_forall fun q => Quotient.exists_rep q
    rw [← this, ← image_univ]
    exact isPreconnected_univ.image _ continuous_quotient_mk'.continuousOn⟩
  rw [setOf_isSingularOrbit_or_isExceptionalOrbit_eq hG hM]
  exact ⟨exists_isCompact_inter_connectedComponentIn_nonprincipal_nonempty hMe ho hft hG hM,
    finite_image_connectedComponentIn_nonprincipal hMe ho hft hG hM⟩

end CompactTransformationGroups
