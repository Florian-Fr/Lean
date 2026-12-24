module

public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.LocallySmoothOrbitTypes
public import TopComb.CompactLie.LieBridge

/-!
# Finite lists of orbit types

C. T. Yang, *On a problem of Montgomery*, §2. A linear slice gives a whole
invariant open neighborhood with finitely many orbit types. Choosing one
point per type gives a list of stabilizers in the neighborhood itself.
-/

@[expose] public section

open Set MulAction Pointwise
open scoped ContDiff

namespace TopComb

variable {G X : Type*} [Group G] [MulAction G X]

/-- Choose one representative point per conjugacy class of stabilizers meeting a set. -/
theorem finite_stabilizer_representatives {U : Set X}
    (hf : (orbitTypeOf G '' U).Finite) :
    ∃ s : Finset X, ↑s ⊆ U ∧ ∀ y ∈ U, ∃ z ∈ s,
      (stabilizer G y).IsConjugate (stabilizer G z) := by
  classical
  let T := ↥(orbitTypeOf G '' U)
  have : Fintype T := hf.fintype
  choose r hr he using fun t : T => t.property
  refine ⟨Finset.univ.image r, ?_, fun y hy => ?_⟩
  · intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    exact hr t
  · let t : T := ⟨_, y, hy, rfl⟩
    exact ⟨r t, Finset.mem_image_of_mem _ (Finset.mem_univ t),
      OrbitType.mk_eq_mk_iff.mp (he t).symm⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I J ∞ G M]

include I J

/-- Local finiteness for a smooth action, with an invariant open neighborhood. -/
theorem exists_open_finite_orbitTypes (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      (orbitTypeOf G '' U).Finite := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  obtain ⟨S, hs⟩ := isLocallySmooth_of_contMDiffSMul I J G M x
  refine ⟨(univ : Set G) • S, hs.1.isOpen_smul isOpen_univ,
    ⟨1, mem_univ _, x, hs.1.mem, one_smul _ _⟩, ?_,
    hs.finite_image_orbitTypeOf (isFiniteDimRealLieGroup_of_lieGroup I G)⟩
  rintro g _ ⟨a, _, y, hy, rfl⟩
  exact ⟨g * a, mem_univ _, y, hy, mul_smul _ _ _⟩

/-- Yang's compact corollary, with the representatives in the manifold. -/
theorem finite_orbitTypes_of_smooth_compact (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold J ∞ M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
    [ContMDiffSMul I J ∞ G M] [CompactSpace M] :
    ∃ s : Finset M, ∀ y : M, ∃ z ∈ s, (stabilizer G y).IsConjugate (stabilizer G z) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have hf := (isLocallySmooth_of_contMDiffSMul I J G M).finite_image_orbitTypeOf
    (isFiniteDimRealLieGroup_of_lieGroup I G) isCompact_univ
  obtain ⟨s, -, hs⟩ := finite_stabilizer_representatives hf
  exact ⟨s, fun y => hs y (mem_univ _)⟩

end TopComb
