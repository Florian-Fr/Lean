module

public import TopComb.MetricThickening.Vietoris.Reweight
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Dugundji's extension theorem

Let `A` be a closed subset of a metrizable space `Z`, and let `C` be a nonempty convex subset of a
locally convex real vector space. Every continuous map `A → C` has a continuous extension `Z → C`
(`TopComb.exists_continuous_extension_convex`; J. Dugundji, *An extension of Tietze's theorem*,
Pacific J. Math. 1 (1951), 353–367, Theorem 4.1). Neither `C` nor the vector space has to be
complete, and `C` need not be closed. The extension is given by Dugundji's formula: on `Z ∖ A` it is
`z ↦ ∑ⱼ ρⱼ(z) f(aⱼ)` for a partition of unity `ρ` whose functions are positive only on sets that are
small compared with their distance from `A`, and for points `aⱼ ∈ A` near these sets.

The finitely supported probability measures on a metric space `X`, with the first Wasserstein
distance, are isometric to a convex subset of a normed space. Hence every continuous map from a
nonempty closed subset of `Z` to `TopComb.FiniteProbability X` extends to `Z`
(`TopComb.exists_continuous_extension_finiteProbability`).

Source: J. Dugundji, loc. cit.; for spaces of measures, new; see
`new-results/metric-thickenings`.
-/

noncomputable section

open Set Metric Filter Topology Function TopologicalSpace

universe u v

namespace TopComb

/-- **Dugundji's extension theorem** (J. Dugundji, *An extension of Tietze's theorem*, Pacific J.
Math. 1 (1951), 353–367, Theorem 4.1): a continuous map from a closed subset of a metrizable space
to a nonempty convex subset `C` of a locally convex real vector space extends to a continuous map of
the whole space with values in `C`. -/
theorem exists_continuous_extension_convex {Z : Type v} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {A : Set Z} (hA : IsClosed A) {E : Type u} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {C : Set E} (hC : Convex ℝ C) (hCne : C.Nonempty) {f : A → E}
    (hf : Continuous f) (hfC : ∀ a, f a ∈ C) :
    ∃ F : C(Z, E), (∀ a : A, F a = f a) ∧ ∀ z, F z ∈ C := by
  classical
  let := pseudoMetrizableSpacePseudoMetric Z
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨.const Z hCne.some, fun a => a.2.elim, fun _ => hCne.some_mem⟩
  have hpos (z : (Aᶜ : Set Z)) : 0 < infDist z.1 A :=
    (hA.notMem_iff_infDist_pos hne).1 z.2
  -- the partition of unity on the complement and the points of `A`
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := (Aᶜ : Set Z)) isClosed_univ
    (fun j => ball j (infDist j.1 A / 4)) (fun _ => isOpen_ball)
    fun j _ => mem_iUnion.2 ⟨j, mem_ball_self (by linarith [hpos j])⟩
  have hnear (j : (Aᶜ : Set Z)) : ∃ a : A, dist j.1 a.1 < 2 * infDist j.1 A := by
    obtain ⟨a, ha, h⟩ := (infDist_lt_iff hne).1 (show infDist j.1 A < 2 * infDist j.1 A by
      linarith [hpos j])
    exact ⟨⟨a, ha⟩, h⟩
  choose a ha using hnear
  -- the chosen points are close to the points where the functions are positive
  have hclose {j z : (Aᶜ : Set Z)} (h : ρ j z ≠ 0) (b : Z) (hb : b ∈ A) :
      dist (a j).1 b ≤ 4 * dist z.1 b := by
    have h1 : dist z.1 j.1 < infDist j.1 A / 4 := mem_ball.1 (hρ j (subset_closure h))
    have h2 : infDist j.1 A ≤ infDist z.1 A + dist j.1 z.1 := infDist_le_infDist_add_dist
    have h3 : infDist z.1 A ≤ dist z.1 b := infDist_le_dist_of_mem hb
    have h4 := dist_triangle4 (a j).1 j.1 z.1 b
    rw [dist_comm (a j).1 j.1] at h4
    rw [dist_comm z.1 j.1] at h1
    linarith [ha j]
  let G (z : (Aᶜ : Set Z)) : E := ∑ᶠ j, ρ j z • f (a j)
  have hG : Continuous G := ρ.continuous_finsum_smul fun _ _ _ => continuousAt_const
  have hGmem {C' : Set E} (hC' : Convex ℝ C') (z : (Aᶜ : Set Z))
      (h : ∀ j, ρ j z ≠ 0 → f (a j) ∈ C') : G z ∈ C' :=
    ρ.finsum_smul_mem_convex (g := fun j _ => f (a j)) (mem_univ z) h hC'
  let F (z : Z) : E := if h : z ∈ A then f ⟨z, h⟩ else G ⟨z, h⟩
  have hFA (z : Z) (h : z ∈ A) : F z = f ⟨z, h⟩ := dite_eq_left h
  have hFG (z : Z) (h : z ∉ A) : F z = G ⟨z, h⟩ := dite_eq_right h
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    by_cases h₀ : z₀ ∈ A
    · refine ((LocallyConvexSpace.convex_basis (𝕜 := ℝ) (F z₀)).tendsto_right_iff).2 ?_
      rintro W ⟨hW, hWc⟩
      rw [hFA z₀ h₀] at hW
      obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt hW)
      have hmem (b : A) (hb : dist b.1 z₀ < δ) : f b ∈ W := hδW (mem_ball.2 hb)
      filter_upwards [ball_mem_nhds z₀ (show 0 < δ / 4 by linarith)] with z hz
      rw [mem_ball] at hz
      by_cases h : z ∈ A
      · rw [hFA z h]
        exact hmem _ (hz.trans (by linarith))
      · rw [hFG z h]
        exact hGmem hWc _ fun j hj => hmem _ ((hclose hj z₀ h₀).trans_lt (by linarith))
    · have hc : ContinuousOn F Aᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hG.congr fun z => (hFG z.1 z.2).symm
      exact hc.continuousAt (hA.isOpen_compl.mem_nhds h₀)
  refine ⟨⟨F, hF⟩, fun b => hFA b.1 b.2, fun z => ?_⟩
  by_cases h : z ∈ A
  · exact mem_of_eq_of_mem (hFA z h) (hfC _)
  · exact mem_of_eq_of_mem (hFG z h) (hGmem hC _ fun j _ => hfC _)

variable {X : Type u} [MetricSpace X]

/-- The image of the finitely supported probability measures under the dual embedding is convex. -/
theorem FiniteProbability.convex_range_dualEmbedding (x₀ : X) :
    Convex ℝ (range (dualEmbedding x₀)) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ s t hs ht hst
  obtain rfl := eq_sub_of_add_eq hst
  refine ⟨mix ⟨t, ht, sub_nonneg.1 hs⟩ μ ν, ?_⟩
  ext f
  rw [dualEmbedding_apply, linearExt_mix, add_apply, smul_apply, smul_apply, dualEmbedding_apply,
    dualEmbedding_apply, smul_eq_mul, smul_eq_mul]

/-- **Dugundji's extension theorem for spaces of measures**: a continuous map from a nonempty closed
subset of a metrizable space to the finitely supported probability measures on a metric space
extends to the whole space. -/
theorem exists_continuous_extension_finiteProbability {Z : Type v} [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {A : Set Z} (hA : IsClosed A) (hne : A.Nonempty)
    {f : A → FiniteProbability X} (hf : Continuous f) :
    ∃ F : C(Z, FiniteProbability X), ∀ a : A, F a = f a := by
  obtain ⟨x₀, -⟩ := (f ⟨hne.some, hne.some_mem⟩).support_nonempty
  have hiso := FiniteProbability.isometry_dualEmbedding x₀
  obtain ⟨F, hF, hFC⟩ := exists_continuous_extension_convex hA
    (FiniteProbability.convex_range_dualEmbedding x₀) ⟨_, f ⟨hne.some, hne.some_mem⟩, rfl⟩
    (hiso.continuous.comp hf) fun a => mem_range_self _
  choose g hg using hFC
  refine ⟨⟨g, hiso.isEmbedding.continuous_iff.2 (F.continuous.congr fun z => (hg z).symm)⟩,
    fun a => hiso.injective ?_⟩
  exact (hg a).trans (hF a)

end TopComb
