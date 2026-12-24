module

public import TopComb.TransformationGroups.HomotopicHomomorphisms.Conjugate
public import TopComb.TransformationGroups.SmoothExercises.ClosedSubsets
public import TopComb.TransformationGroups.SmoothExercises.ConjugationAction
public import TopComb.TransformationGroups.SmoothExercises.CosetFunctions
public import TopComb.TransformationGroups.SmoothExercises.LinearTubes

/-!
# Chapter I, Section 5: exercises

Exercises of (5.18) of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 45–46). A compact Lie
group is a compact group with a smooth structure `LieGroup I ∞ G` on a finite-dimensional model.

* `exercise_I_5_18_1`, `exercise_I_5_18_2`: homotopic homomorphisms of compact Lie groups are
  conjugate, but not those of non-compact Lie groups;
* `exercise_I_5_18_3`, `exercise_I_5_18_3_compact`: vectors with a given isotropy group;
* `exercise_I_5_18_6`: the action on the space of closed subsets of `G/H`;
* `exercise_I_5_18_7`: the principal orbit type of the conjugation action;
* `exercise_I_5_18_9`: restriction of locally smooth actions to closed subgroups.
-/

public section

open Set Topology MulAction TopComb Manifold TopologicalSpace Metric

open scoped ContDiff Manifold

namespace TomDieck

section Homomorphisms

variable {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
  {MH : Type*} [TopologicalSpace MH] (IH : ModelWithCorners ℝ EH MH)
  {H : Type*} [TopologicalSpace H] [ChartedSpace MH H] [Group H] [LieGroup IH ∞ H] [CompactSpace H]
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  {MK : Type*} [TopologicalSpace MK] (IK : ModelWithCorners ℝ EK MK)
  {K : Type*} [TopologicalSpace K] [ChartedSpace MK K] [Group K] [LieGroup IK ∞ K] [CompactSpace K]

include IH IK

/-- **Exercise I.(5.18) 1** (p. 45). Let `h : H × [0, 1] → K` be a homotopy of continuous
homomorphisms between compact Lie groups. Then there exists `k ∈ K` such that
`h(x, 0) = k h(x, 1) k⁻¹` for all `x ∈ H`. -/
theorem exercise_I_5_18_1 (h : H × unitInterval → K) (hh : Continuous h)
    (hmul : ∀ (t : unitInterval) (x y : H), h (x * y, t) = h (x, t) * h (y, t)) :
    ∃ k : K, ∀ x : H, h (x, 0) = k * h (x, 1) * k⁻¹ :=
  exists_forall_eq_conj_of_preconnectedSpace (isFiniteDimRealLieGroup_of_lieGroup IH H)
    (isFiniteDimRealLieGroup_of_lieGroup IK K)
    (h := fun t : unitInterval ↦ MonoidHom.mk' (fun x ↦ h (x, t)) (hmul t))
    (hh.comp (continuous_snd.prodMk continuous_fst)) 0 1

end Homomorphisms

/-- **Exercise I.(5.18) 2** (p. 45). For non-compact Lie groups the result of Exercise 1 does not
hold in general: for the Lie group `ℝ`, written multiplicatively, `h(x, t) = t x` is a homotopy of
continuous homomorphisms `ℝ → ℝ`, but `h(-, 0)` is not conjugate to `h(-, 1)`. -/
theorem exercise_I_5_18_2 :
    ∃ h : Multiplicative ℝ × unitInterval → Multiplicative ℝ, Continuous h ∧
      (∀ (x : ℝ) (t : unitInterval),
        h (Multiplicative.ofAdd x, t) = Multiplicative.ofAdd ((t : ℝ) * x)) ∧
      (∀ (t : unitInterval) (x y : Multiplicative ℝ), h (x * y, t) = h (x, t) * h (y, t)) ∧
      ¬ ∃ k : Multiplicative ℝ, ∀ x : Multiplicative ℝ, h (x, 0) = k * h (x, 1) * k⁻¹ := by
  obtain ⟨h, hc, hx, hn⟩ := not_exists_conj_smul_real
  refine ⟨fun p ↦ h p.2 p.1, ?_, fun x t ↦ hx t x, fun t x y ↦ map_mul (h t) x y, ?_⟩
  · exact hc.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  · have h1 := hn ((0 : unitInterval) : ℝ) ((1 : unitInterval) : ℝ) (by simp)
    exact h1

/-- **Exercise I.(5.18) 3** (p. 45), finite groups. Let `H` be a subgroup of the finite group `G`
and `V = ℝ(G/H)` the permutation representation with basis `G/H`. There exists `v ∈ V` with
`G_v = H`. -/
theorem exercise_I_5_18_3 {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ v : MonoidAlgebra ℝ (G ⧸ H),
      ∀ g : G, Representation.ofMulAction ℝ G (G ⧸ H) g v = v ↔ g ∈ H :=
  ⟨_, ofMulAction_single_one_eq_iff ℝ H⟩

/-- **Exercise I.(5.18) 6** (p. 45), the Hausdorff metric. For nonempty compact subsets `A` and `B`
of a metric space, the metric `d(A, B) = max_a d(a, B) + max_b d(A, b)` of p. 41 and the Hausdorff
distance `d_H` satisfy `d_H(A, B) ≤ d(A, B) ≤ 2 d_H(A, B)`, so that they define the same
topology. -/
theorem exercise_I_5_18_6_metric {X : Type*} [MetricSpace X] (A B : NonemptyCompacts X) :
    letI d := sSup ((fun a ↦ infDist a (B : Set X)) '' (A : Set X)) +
      sSup ((fun b ↦ infDist b (A : Set X)) '' (B : Set X))
    dist A B ≤ d ∧ d ≤ 2 * dist A B :=
  ⟨hausdorffDist_le_sSup_add_sSup A.isCompact B.isCompact,
    sSup_add_sSup_le_two_mul_hausdorffDist A.isCompact B.isCompact A.nonempty B.nonempty⟩

section LieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

include I

/-- **Exercise I.(5.18) 3** (p. 45), compact Lie groups. Let `H` be a closed subgroup of the compact
Lie group `G`. In the representation of `G` on the space `V = C(G/H, ℝ)` of the continuous functions
on `G/H`, by `(g f)(x) = f(g⁻¹ x)`, there exists `v` with `G_v = H`. The action `G × V → V` is
continuous, and `V` is infinite-dimensional if `G/H` is infinite. -/
theorem exercise_I_5_18_3_compact (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ ρ : Representation ℝ G C(G ⧸ H, ℝ),
      (∀ (g : G) (f : C(G ⧸ H, ℝ)) (x : G ⧸ H), ρ g f x = f (g⁻¹ • x)) ∧
      (Continuous fun p : G × C(G ⧸ H, ℝ) ↦ ρ p.1 p.2) ∧
      (Infinite (G ⧸ H) → ¬ FiniteDimensional ℝ C(G ⧸ H, ℝ)) ∧
      ∃ v : C(G ⧸ H, ℝ), ∀ g : G, ρ g v = v ↔ g ∈ H := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  have : IsClosed (H : Set G) := hH
  have := metrizableSpace_quotient_of_isFiniteDimRealLieGroup hG H hH
  exact ⟨cosetFunctionRep H, fun _ _ _ ↦ rfl, continuous_cosetFunctionRep H,
    fun _ ↦ not_finiteDimensional_continuousMap _, exists_cosetFunctionRep_eq_iff H hH⟩

omit [FiniteDimensional ℝ E] in
/-- **Exercise I.(5.18) 6** (p. 45). Let `H` be a closed subgroup of the compact Lie group `G`. The
action `(g, A) ↦ g A` of `G` on the space of the nonempty closed subsets of `G/H`, with the topology
of the Hausdorff metric, is continuous. As `G/H` is compact, the nonempty closed subsets are the
nonempty compact ones. The isotropy group of the point `{eH}` is `H`. -/
theorem exercise_I_5_18_6 (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    (∀ A : Set (G ⧸ H), IsClosed A ∧ A.Nonempty ↔ ∃ K : NonemptyCompacts (G ⧸ H), (K : Set _) = A) ∧
    ∃ act : MulAction G (NonemptyCompacts (G ⧸ H)),
      (∀ (g : G) (A : NonemptyCompacts (G ⧸ H)),
        ((act.smul g A : NonemptyCompacts (G ⧸ H)) : Set (G ⧸ H)) = (fun x ↦ g • x) '' A) ∧
      (Continuous fun p : G × NonemptyCompacts (G ⧸ H) ↦ act.smul p.1 p.2) ∧
      stabilizer G ({((1 : G) : G ⧸ H)} : NonemptyCompacts (G ⧸ H)) = H := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (H : Set G) := hH
  refine ⟨fun A ↦ ⟨fun h ↦ ⟨⟨⟨A, h.1.isCompact⟩, h.2⟩, rfl⟩, ?_⟩,
    nonemptyCompactsMulAction G (G ⧸ H), coe_smul_nonemptyCompacts, ?_, ?_⟩
  · rintro ⟨K, rfl⟩
    exact ⟨K.isCompact.isClosed, K.nonempty⟩
  · let _ := nonemptyCompactsMulAction G (G ⧸ H)
    exact (continuousSMul_nonemptyCompacts G (G ⧸ H)).continuous_smul
  · rw [stabilizer_singleton_nonemptyCompacts]
    ext g
    rw [mem_stabilizer_iff]
    change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]

/-- **Exercise I.(5.18) 7** (p. 45). Let the compact connected Lie group `G` act on itself by
conjugation. The principal orbit type is `G/T`, where `T` is a maximal torus: the principal isotropy
groups are exactly the maximal tori. The isotropy group of `x` is its centralizer, and for every
maximal torus `T` the principal orbit bundle `G_(T)` is open and dense in `G`. -/
theorem exercise_I_5_18_7 [I.Boundaryless] [ConnectedSpace G] :
    (∀ (g : G) (x : ConjugationSpace G), (g • x).val = g * x.val * g⁻¹) ∧
      (∀ x : ConjugationSpace G, stabilizer G x = Subgroup.centralizer {x.val}) ∧
      ∀ T : Subgroup G,
        (IsPrincipalIsotropy G (ConjugationSpace G) T ↔ TauCeti.Lie.IsMaximalTorus T) ∧
        (TauCeti.Lie.IsMaximalTorus T → IsOpen (pointsOfType G T : Set (ConjugationSpace G)) ∧
          Dense (pointsOfType G T : Set (ConjugationSpace G))) :=
  ⟨fun _ _ ↦ rfl, stabilizer_conjugationSpace, fun _ ↦
    ⟨isPrincipalIsotropy_conjugationSpace_iff I, fun hT ↦
      have h := isOpen_dense_pointsOfType_conjugationSpace I hT
      ⟨h.1, h.2.1⟩⟩⟩

/-- **Exercise I.(5.18) 9** (pp. 45–46). Let the action of the compact Lie group `G` on `X` be
locally smooth: for each `x ∈ X` there are a representation space `V` of `H = G_x` and a
`G`-homeomorphism `φ` from `G ×_H V` onto an open `G`-neighbourhood of `x`, with `φ[g, 0] = g x`.
Let `K` be a closed subgroup of `G`. Then `X` is locally smooth as a `K`-space; the representation
spaces of the isotropy groups of `K` may be taken to be orthogonal representations on `ℝᵐ`. -/
theorem exercise_I_5_18_9 {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] (V : X → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [∀ x, FiniteDimensional ℝ (V x)] [∀ x, DistribMulAction (stabilizer G x) (V x)]
    [∀ x, SMulCommClass (stabilizer G x) ℝ (V x)] [∀ x, ContinuousSMul (stabilizer G x) (V x)]
    (hX : ∀ x : X, ∃ φ, IsLinearTubeAt G x (V x) φ) (K : Subgroup G)
    (hK : IsClosed (K : Set G)) :
    ∀ x : X, ∃ (m : ℕ) (ρ : stabilizer K x →* Matrix.orthogonalGroup (Fin m) ℝ),
      Continuous ρ ∧
      letI := orthogonalDistribMulAction ρ
      ∃ φ, IsLinearTubeAt K x (EuclideanSpace ℝ (Fin m)) φ := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have h : IsLocallySmooth G X := fun x ↦
    let ⟨_, hφ⟩ := hX x
    ⟨_, isLinearSlice_of_isLinearTubeAt hφ⟩
  exact isLocallySmooth_iff_forall_isLinearTubeAt.1 (h.subgroup hG K hK)

end LieGroups

end TomDieck
