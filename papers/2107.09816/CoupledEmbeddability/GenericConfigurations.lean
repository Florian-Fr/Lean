module

public import TopComb.Coupled.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section

/-!
# Rectangle configurations for generic coupled embeddings

A coupled embedding is nonvanishing under the rectangular-difference operator on the open set of
pairs of distinct points in each factor. A countable compact cover subordinate to open neighborhoods
allows this condition to be tested on compact subsets where a single perturbation works.
-/

noncomputable section

open Filter Set Topology TopComb.Coupled
open scoped ContDiff Manifold

namespace CoupledEmbeddability

/-- Nondegenerate ordered rectangle configurations in a product. -/
def rectangleDomain (M N : Type*) : Set ((M × M) × (N × N)) :=
  {z | z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2}

theorem isOpen_rectangleDomain (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] : IsOpen (rectangleDomain M N) :=
  (isOpen_ne_fun (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)).inter
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))

/-- The rectangular difference as a function on the ambient product of ordered pairs. -/
def rectangleDifference {M N V : Type*} [AddCommGroup V]
    (f : M × N → V) (z : (M × M) × (N × N)) : V :=
  rectangularDifference f z.1.1 z.1.2 z.2.1 z.2.2

theorem isCoupledEmbedding_iff_rectangleDifference_ne_zero {M N V : Type*} [AddCommGroup V]
    {f : M × N → V} :
    IsCoupledEmbedding f ↔ ∀ z ∈ rectangleDomain M N, rectangleDifference f z ≠ 0 := by
  constructor
  · intro h z hz
    exact h z.1.1 z.1.2 z.2.1 z.2.2 hz.1 hz.2
  · intro h x₁ x₂ y₁ y₂ hx hy
    exact h ((x₁, x₂), (y₁, y₂)) ⟨hx, hy⟩

theorem continuous_rectangleDifference {M N V : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    {f : M × N → V} (hf : Continuous f) : Continuous (rectangleDifference f) := by
  unfold rectangleDifference rectangularDifference
  fun_prop

section Smooth

variable {M N E F H K V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

theorem contMDiff_rectangleDifference {k : ℕ∞ω} {f : M × N → V}
    (hf : ContMDiff (I.prod J) 𝓘(ℝ, V) k f) :
    ContMDiff ((I.prod I).prod (J.prod J)) 𝓘(ℝ, V) k (rectangleDifference f) := by
  have hx₁ : ContMDiff ((I.prod I).prod (J.prod J)) I k
      (fun z : (M × M) × (N × N) => z.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have hx₂ : ContMDiff ((I.prod I).prod (J.prod J)) I k
      (fun z : (M × M) × (N × N) => z.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hy₁ : ContMDiff ((I.prod I).prod (J.prod J)) J k
      (fun z : (M × M) × (N × N) => z.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have hy₂ : ContMDiff ((I.prod I).prod (J.prod J)) J k
      (fun z : (M × M) × (N × N) => z.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  unfold rectangleDifference rectangularDifference
  exact (((hf.comp (hx₁.prodMk hy₁)).add (hf.comp (hx₂.prodMk hy₂))).sub
    (hf.comp (hx₁.prodMk hy₂))).sub (hf.comp (hx₂.prodMk hy₁))

end Smooth

/-- An open set in a locally compact second countable space admits a countable compact cover
subordinate to a given open cover. Empty compact sets require no choice of a cover member. -/
theorem exists_subordinate_compact_cover {X ι : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {R : Set X} (hR : IsOpen R)
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcover : R ⊆ ⋃ i, U i) :
    ∃ K : ℕ → Set X,
      (∀ n, IsCompact (K n) ∧ K n ⊆ R ∧ ((K n).Nonempty → ∃ i, K n ⊆ U i)) ∧
      ⋃ n, K n = R := by
  have : LocallyCompactSpace R := hR.locallyCompactSpace
  have hex (x : R) : ∃ K ∈ 𝓝 x, IsCompact K ∧ ∃ i, K ⊆ Subtype.val ⁻¹' U i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover x.2)
    obtain ⟨K, hK, hsub, hcomp⟩ := local_compact_nhds
      (((hU i).preimage continuous_subtype_val).mem_nhds hi)
    exact ⟨K, hK, hcomp, i, hsub⟩
  choose K hK hKcomp hKsub using hex
  obtain ⟨S, hSc, hSuniv⟩ := TopologicalSpace.countable_cover_nhds hK
  let P (s : Set R) := IsCompact s ∧ (s.Nonempty → ∃ i, s ⊆ Subtype.val ⁻¹' U i)
  have hP : ∃ s, P s := ⟨∅, isCompact_empty, by simp⟩
  obtain ⟨F, hF, hFuniv⟩ := (exists_seq_cover_iff_countable hP).2
    ⟨K '' S, hSc.image K, by rintro _ ⟨x, _, rfl⟩; exact ⟨hKcomp x, fun _ => hKsub x⟩,
      (sUnion_image K S).trans hSuniv⟩
  refine ⟨fun n => Subtype.val '' F n, fun n => ?_, ?_⟩
  · refine ⟨(hF n).1.image continuous_subtype_val, Subtype.coe_image_subset R _, ?_⟩
    intro hn
    obtain ⟨i, hi⟩ := (hF n).2 (image_nonempty.mp hn)
    exact ⟨i, image_subset_iff.2 hi⟩
  · rw [← image_iUnion, hFuniv, image_univ, Subtype.range_coe]

end CoupledEmbeddability
