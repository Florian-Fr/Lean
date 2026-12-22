module

public import CoupledEmbeddability.Multijet
public import TopComb.Manifold.Multijet.Dimension

/-!
# The failure locus of a generic smooth map

The defining equation of Σ in §3.1 is a surjective linear combination of the four
values. Its pullback by the rectangle section is the rectangular difference.
-/

@[expose] public section

noncomputable section

open Set Module ContMDiffMap TopComb.Coupled TopComb.Multijet
open scoped ContDiff Manifold TauCeti.ManifoldStrongWhitney

namespace CoupledEmbeddability

variable {M N : Type*} {p q d : ℕ}
local notation "E" d:max => EuclideanSpace ℝ (Fin d)
local notation "Rectangles" => (M × M) × (N × N)

/-- The ordered nondegenerate rectangles whose images solve the parallelogram equation. -/
def failureLocus {V : Type*} [AddCommGroup V] (f : M × N → V) : Set Rectangles :=
  {z | z ∈ rectangleDomain M N ∧ rectangleDifference f z = 0}

theorem failureLocus_eq_empty_iff {V : Type*} [AddCommGroup V] {f : M × N → V} :
    failureLocus f = ∅ ↔ IsCoupledEmbedding f := by
  rw [isCoupledEmbedding_iff_rectangleDifference_ne_zero, eq_empty_iff_forall_notMem]
  simp [failureLocus]

/-- Linear map defining Σ in the vertical coordinates. -/
def parallelogramMap (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (Fin 4 → V) →L[ℝ] V :=
  let e := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => V)
  e 0 + e 1 - e 2 - e 3

theorem surjective_parallelogramMap (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Function.Surjective (parallelogramMap V) := by
  intro v
  refine ⟨![v, 0, 0, 0], ?_⟩
  change v + 0 - 0 - 0 = v
  simp

theorem rectangleDifference_eq_testMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : M × N → V) : rectangleDifference f = testMap corner (parallelogramMap V) 0 f := by
  funext z
  exact (sub_zero (rectangleDifference f z)).symm

variable [TopologicalSpace M] [ChartedSpace (E p) M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace (E q) N] [T2Space N]
  [IsManifold 𝓘(ℝ, E p) ∞ M] [IsManifold 𝓘(ℝ, E q) ∞ N]
  [SecondCountableTopology M] [SecondCountableTopology N]

local notation "RModel" =>
  (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, E p) 𝓘(ℝ, E p))
    (ModelWithCorners.prod 𝓘(ℝ, E q) 𝓘(ℝ, E q)))
local notation "Maps" =>
  C^∞⟮ModelWithCorners.prod 𝓘(ℝ, E p) 𝓘(ℝ, E q), M × N; 𝓘(ℝ, E d), E d⟯

/-- Transversality to the equation defining Σ holds generically in all dimensions. -/
theorem generic_rectangleDifference :
    ResidualGδ {f : Maps | RegularOn RModel (rectangleDomain M N) (rectangleDifference f)} ∧
      Dense {f : Maps | RegularOn RModel (rectangleDomain M N) (rectangleDifference f)} := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E p) M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (E q) N
  have : BaireSpace Maps := baireSpace_smoothMaps_strong
  suffices h : ResidualGδ {f : Maps | RegularOn RModel (rectangleDomain M N)
      (rectangleDifference f)} from ⟨h, h.dense⟩
  simp only [rectangleDifference_eq_testMap]
  exact (generic_testMap (t := manifoldStrongWhitneyTopology) le_rfl
    manifoldStrongWhitneyTopology_le_manifoldWeakWhitneyTopology contMDiff_corner
    (surjective_parallelogramMap (E d)) (b := 0) contMDiff_const (isOpen_rectangleDomain M N)
    (fun _ hz => corner_injective hz)).1

/-- **Remark 3.2.** In the range `d ≤ 2(p+q)` the failure locus of a generic map
is a possibly empty smooth embedded submanifold of dimension `2(p+q) - d`. -/
theorem remark_3_2 (hd : d ≤ 2 * (p + q)) :
    ∃ T : Set Maps, ResidualGδ T ∧ Dense T ∧
      ∀ f ∈ T, ∃ n : ℕ, n + d = 2 * (p + q) ∧
        IsEmbeddedOfDimension RModel (failureLocus f) n := by
  obtain ⟨hr, hdense⟩ := generic_rectangleDifference (M := M) (N := N)
    (p := p) (q := q) (d := d)
  refine ⟨_, hr, hdense, fun f hf => ⟨2 * (p + q) - d, Nat.sub_add_cancel hd, ?_⟩⟩
  have hdim : 2 * (p + q) - d = finrank ℝ ((E p × E p) × (E q × E q)) - finrank ℝ (E d) := by
    simp only [finrank_prod, finrank_euclideanSpace_fin]
    omega
  rw [hdim]
  exact isEmbeddedOfDimension_regular_zero (isOpen_rectangleDomain M N)
    (contMDiff_rectangleDifference f.contMDiff)
    (fun z hz h => TauCeti.isRegularPoint_iff.mp (hf z hz h))

/-- The dimension argument of Theorem 1.7(a) also works on noncompact manifolds in
the strong Whitney topology. -/
theorem theorem_1_7_a_strong (hd : 2 * (p + q) < d) :
    ResidualGδ {f : Maps | IsCoupledEmbedding f} ∧ Dense {f : Maps | IsCoupledEmbedding f} := by
  have he : {f : Maps | IsCoupledEmbedding f} =
      {f : Maps | RegularOn RModel (rectangleDomain M N) (rectangleDifference f)} := by
    ext f
    constructor
    · intro hf z hz h
      exact (isCoupledEmbedding_iff_rectangleDifference_ne_zero.mp hf z hz h).elim
    · intro hf
      apply failureLocus_eq_empty_iff.mp
      have hdim : finrank ℝ ((E p × E p) × (E q × E q)) < finrank ℝ (E d) := by
        simp only [finrank_prod, finrank_euclideanSpace_fin]
        omega
      exact regular_zero_eq_empty_of_finrank_lt (K := RModel) (F := rectangleDifference f)
        (fun z hz h => TauCeti.isRegularPoint_iff.mp (hf z hz h)) hdim
  rw [he]
  exact generic_rectangleDifference

end CoupledEmbeddability
