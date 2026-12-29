module

public import TopComb.MetricThickening.Vietoris.HomotopyEquivalence
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

/-!
# Small homotopies on metric thickenings

Let `K` be a simplicial complex with open faces on a metric space. For every open cover `𝒪` of the
metric thickening of `K` there is a continuous map `G` from the thickening to the realization of `K`
such that the composition of `G` with the natural map is `𝒪`-homotopic to the identity: every path
of the homotopy lies in a member of `𝒪` (`TopComb.HasOpenFaces.exists_small_homotopy`). In other
words, the thickening is dominated by a simplicial complex with arbitrarily small homotopies.

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Set Metric Filter Topology
open scoped unitInterval

universe u

namespace TopComb

open FiniteProbability ComplexThickening

/-- For an open cover of a metric space there is a positive continuous function `ρ` such that the
ball of radius `ρ(y)` around every point `y` lies in a member of the cover. -/
theorem exists_continuous_ball_subset {Y : Type*} [MetricSpace Y] {𝒪 : Set (Set Y)}
    (hopen : ∀ O ∈ 𝒪, IsOpen O) (hcover : ⋃₀ 𝒪 = univ) :
    ∃ ρ : C(Y, ℝ), ∀ y, 0 < ρ y ∧ ∃ O ∈ 𝒪, ball y (ρ y) ⊆ O := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun y => {r : ℝ | 0 < r ∧ ∃ O ∈ 𝒪, ball y r ⊆ O}) (fun y => ?_) fun y => ?_
  · refine OrdConnected.convex ⟨fun a ha b hb c hc => ⟨ha.1.trans_le hc.1, ?_⟩⟩
    obtain ⟨O, hO, h⟩ := hb.2
    exact ⟨O, hO, (ball_subset_ball hc.2).trans h⟩
  · obtain ⟨O, hO, hy⟩ := mem_sUnion.1 (hcover.symm ▸ mem_univ y)
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hopen O hO) y hy
    refine ⟨r / 2, mem_of_superset (ball_mem_nhds y (half_pos hr)) fun z hz =>
      ⟨half_pos hr, O, hO, ?_⟩⟩
    refine (ball_subset_ball' ?_).trans h
    linarith [mem_ball.1 hz]

variable {X : Type u} [MetricSpace X]

/-- **Small homotopies.** Let `K` be a complex with open faces and let `𝒪` be an open cover of
its metric thickening. There are a continuous map `G` from the thickening to the realization of `K`
and a homotopy from the identity to the composition of `G` with the natural map such that every path
of the homotopy lies in a member of `𝒪`. -/
theorem HasOpenFaces.exists_small_homotopy {K : AbstractSimplicialComplex X} (hK : HasOpenFaces K)
    {𝒪 : Set (Set (ComplexThickening K))} (hopen : ∀ O ∈ 𝒪, IsOpen O) (hcover : ⋃₀ 𝒪 = univ) :
    ∃ (G : C(ComplexThickening K, K.Realization))
      (H : (ContinuousMap.id (ComplexThickening K)).Homotopy ((toThickening K).comp G)),
      ∀ μ, ∃ O ∈ 𝒪, ∀ t, H (t, μ) ∈ O := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hE (μ : ComplexThickening K) : False := hX.false μ.1.support_nonempty.choose
    let G : C(ComplexThickening K, K.Realization) :=
      ⟨fun μ => (hE μ).elim, continuous_of_const fun μ => (hE μ).elim⟩
    have h : (toThickening K).comp G = .id _ := ContinuousMap.ext fun μ => (hE μ).elim
    exact ⟨G, h ▸ .refl _, fun μ => (hE μ).elim⟩
  obtain ⟨ρ, hρ⟩ := exists_continuous_ball_subset hopen hcover
  have he : Continuous fun μ : ComplexThickening K => linearExt (radialWeight x₀) μ.1 :=
    (continuous_linearExt_radialWeight x₀).comp continuous_subtype_val
  have he0 (μ : ComplexThickening K) : 0 < linearExt (radialWeight x₀) μ.1 :=
    one_pos.trans_le (one_le_linearExt_radialWeight x₀ μ.1)
  obtain ⟨G, R, hR, hG, hGd, hRd⟩ := exists_approximation_thickening hK x₀
    (θ := fun μ => ρ μ / (14 * linearExt (radialWeight x₀) μ.1))
    (ρ.continuous.div (continuous_const.mul he) fun μ => (mul_pos (by norm_num) (he0 μ)).ne')
    fun μ => div_pos (hρ μ).1 (mul_pos (by norm_num) (he0 μ))
  obtain ⟨H, hH⟩ := exists_homotopy_thickening G R hR hG
  refine ⟨G, H, fun μ => ?_⟩
  obtain ⟨hpos, O, hO, hball⟩ := hρ μ
  have hc (c : ℝ) : c * (ρ μ / (14 * linearExt (radialWeight x₀) μ.1)) *
      linearExt (radialWeight x₀) μ.1 = c / 14 * ρ μ := by
    field_simp [(he0 μ).ne']
  have hd1 : dist (R μ) μ.1 ≤ 13 / 14 * ρ μ := (hRd μ).trans (by rw [hc]; linarith)
  have hd2 : dist (toThickening K (G μ)).1 μ.1 ≤ 13 / 14 * ρ μ := (hGd μ).trans_eq (hc 13)
  refine ⟨O, hO, fun t => hball (mem_ball.2 ?_)⟩
  refine lt_of_le_of_lt (b := 13 / 14 * ρ μ) ?_ (by linarith)
  rcases hH t μ with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine (congrArg (dist · μ.1) hs).trans_le (dist_mix_left_le s ?_ hd1)
    rw [dist_self]
    positivity
  · exact (congrArg (dist · μ.1) hs).trans_le (dist_mix_left_le s hd1 hd2)

end TopComb
