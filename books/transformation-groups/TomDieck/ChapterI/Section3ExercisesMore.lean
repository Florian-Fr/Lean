module

public import TopComb.TransformationGroups.FoundationExercises.ConformalSphere
public import TopComb.TransformationGroups.FoundationExercises.FiniteFixedSets
public import TopComb.TransformationGroups.FoundationExercises.IsometryGroups

/-!
# Chapter I, Section 3: exercises on fixed point sets, isometry groups and conformal groups

Exercises 20 (i), 26 and 27 of (3.25) in Chapter I of T. tom Dieck, *Transformation Groups*
(pp. 31–32), and Theorem 2 of (2.11) (p. 15).

* The group `I(X)` of the isometries of a metric space `X` onto itself is `X ≃ᵢ X`. Its topology is
  induced from the compact-open topology of `C(X, X)`; it is also the topology of pointwise
  convergence.
* The group of the conformal automorphisms of the round sphere `Sⁿ`, the unit sphere of `ℝⁿ⁺¹`, is
  `TopComb.conformalGroup (𝓡 n) Sⁿ`. Its elements are the diffeomorphisms `f` for which there is a
  positive function `c` with `⟨df u, df v⟩ = c(x) ⟨u, v⟩` for all tangent vectors `u`, `v` at `x`.
-/

@[expose] public section

open Set Topology MulAction Manifold TopComb Metric
open scoped ContDiff Manifold

namespace TomDieck

/-- **Exercise I.(3.25).20 (i)** (p. 31). Let `G` be a finite group and `M` a differentiable
`G`-manifold. If the fixed point set `M^H` of a subgroup `H` is nonempty and connected, it is the
fixed point set of an isotropy group; there is a point `x ∈ M^H` with `M^H = M^{G_x}`. (The manifold
is without boundary, Hausdorff and second countable. It need not be connected.) -/
theorem exercise_I_3_25_20_i {G : Type*} [Group G] [Finite G] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B : Type*} [TopologicalSpace B]
    (I : ModelWithCorners ℝ E B) [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace B M] [IsManifold I ∞ M] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] (H : Subgroup G) (hne : (fixedPoints H M).Nonempty)
    (hconn : IsPreconnected (fixedPoints H M)) :
    ∃ x ∈ fixedPoints H M, fixedPoints H M = fixedPoints (stabilizer G x) M :=
  exists_fixedPoints_stabilizer_eq_of_contMDiffConstSMul I H ⟨hne, hconn⟩

/-- **(2.11), Theorem 2** (p. 15). The group of the isometries of a locally compact metric space
with finitely many components, with the compact-open topology, is a locally compact Hausdorff
group. -/
theorem theorem_I_2_11_2 (X : Type*) [MetricSpace X] [LocallyCompactSpace X]
    [Finite (ConnectedComponents X)] :
    IsInducing (fun f : X ≃ᵢ X => (⟨f, f.continuous⟩ : C(X, X))) ∧ IsTopologicalGroup (X ≃ᵢ X) ∧
      T2Space (X ≃ᵢ X) ∧ LocallyCompactSpace (X ≃ᵢ X) :=
  ⟨IsometryEquiv.isInducing_toContinuousMap, inferInstance, inferInstance,
    locallyCompactSpace_isometryGroup X⟩

/-- **Exercise I.(3.25).26** (p. 31), for connected spaces. Let `X` be a connected locally compact
metric space. The action of the isometry group `I(X)`, with the compact-open topology, on `X` is
proper. (By `exercise_I_3_25_26_twoLines` the number of the components matters here: for two
parallel lines the action is not proper. For any number of components see
`exercise_I_3_25_26_properSpace`.) -/
theorem exercise_I_3_25_26 (X : Type*) [MetricSpace X] [LocallyCompactSpace X]
    [PreconnectedSpace X] :
    ∃ _ : MulAction (X ≃ᵢ X) X, (∀ (f : X ≃ᵢ X) (x : X), f • x = f x) ∧
      IsInducing (fun f : X ≃ᵢ X => (⟨f, f.continuous⟩ : C(X, X))) ∧ ProperSMul (X ≃ᵢ X) X :=
  ⟨isometryGroupMulAction X, fun _ _ => rfl, IsometryEquiv.isInducing_toContinuousMap,
    properSMul_isometryGroup⟩

/-- **Exercise I.(3.25).26** (p. 31), a version for spaces with any number of components. Let `X` be
a metric space in which all closed balls are compact. Then the action of the isometry group `I(X)`,
with the compact-open topology, on `X` is proper. -/
theorem exercise_I_3_25_26_properSpace (X : Type*) [MetricSpace X] [ProperSpace X] :
    ∃ _ : MulAction (X ≃ᵢ X) X, (∀ (f : X ≃ᵢ X) (x : X), f • x = f x) ∧
      IsInducing (fun f : X ≃ᵢ X => (⟨f, f.continuous⟩ : C(X, X))) ∧ ProperSMul (X ≃ᵢ X) X :=
  ⟨isometryGroupMulAction X, fun _ _ => rfl, IsometryEquiv.isInducing_toContinuousMap,
    properSMul_isometryGroup_of_properSpace⟩

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Exercise I.(3.25).27** (p. 31), for the spheres `Sⁿ` with `n ≥ 1`. The action of the group of
the conformal automorphisms of `Sⁿ` on `Sⁿ` is not proper, whatever topology the group carries. For
`n = 0` the group is finite, and with the discrete topology its action is proper. -/
theorem exercise_I_3_25_27_sphere {n : ℕ} (hn : 1 ≤ n)
    [TopologicalSpace (conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))] :
    (∀ (f : conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) x,
      f • x = f.1 x) ∧
    ¬ ProperSMul (conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨fun _ _ => rfl, not_properSMul_conformalGroup hn⟩

end TomDieck
