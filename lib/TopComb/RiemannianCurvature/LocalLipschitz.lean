module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UnitInterval

/-!
# A local Lipschitz condition along a curve

Let `γ` and `δ` be curves on `[a, b]` in two spaces. If every parameter has a neighbourhood in which
the distances of points of `δ` are at most `C` times the distances of the corresponding points of
`γ`, then the distance of the end points of `δ` is at most `C` times the length of `γ`.
-/

public section

open Set Topology
open scoped ENNReal

namespace TopComb.RiemannianCurvature

/-- **A local Lipschitz condition along a curve.** If `δ` satisfies the Lipschitz condition with
constant `C` with respect to `γ` near every parameter of `[a, b]`, then the distance of its end
points is at most `C` times the length of `γ`. -/
theorem edist_le_mul_eVariationOn {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {γ : ℝ → X} {δ : ℝ → Y} {a b : ℝ} (hab : a ≤ b) {C : ℝ≥0∞}
    (h : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝[Icc a b] t, ∀ s ∈ U, ∀ s' ∈ U,
      edist (δ s) (δ s') ≤ C * edist (γ s) (γ s')) :
    edist (δ a) (δ b) ≤ C * eVariationOn γ (Icc a b) := by
  have h' : ∀ t : Icc a b, ∃ V : Set (Icc a b), IsOpen V ∧ t ∈ V ∧ ∀ s ∈ V, ∀ s' ∈ V,
      edist (δ s) (δ s') ≤ C * edist (γ s) (γ s') := by
    intro t
    obtain ⟨U, hU, hUC⟩ := h t t.2
    obtain ⟨V, hV, ht, hVU⟩ := mem_nhdsWithin.1 hU
    exact ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, ht,
      fun s hs s' hs' ↦ hUC _ (hVU ⟨hs, s.2⟩) _ (hVU ⟨hs', s'.2⟩)⟩
  choose V hV htV hVC using h'
  obtain ⟨u, hu0, hu, ⟨n, hn⟩, huV⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hV
    fun t _ ↦ mem_iUnion.2 ⟨t, htV t⟩
  have h1 : edist (δ (u 0)) (δ (u n)) ≤
      ∑ i ∈ Finset.range n, edist (δ (u i)) (δ (u (i + 1))) :=
    edist_le_range_sum_edist (fun i ↦ δ (u i)) n
  rw [hu0, hn n le_rfl] at h1
  refine h1.trans ?_
  calc ∑ i ∈ Finset.range n, edist (δ (u i)) (δ (u (i + 1)))
      ≤ ∑ i ∈ Finset.range n, C * edist (γ (u (i + 1))) (γ (u i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨j, hj⟩ := huV i
        rw [edist_comm (γ _)]
        exact hVC j _ (hj ⟨le_rfl, hu i.le_succ⟩) _ (hj ⟨hu i.le_succ, le_rfl⟩)
    _ = C * ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) := by rw [Finset.mul_sum]
    _ ≤ C * eVariationOn γ (Icc a b) := by
        gcongr
        exact eVariationOn.sum_le (u := fun i ↦ (u i : ℝ)) (fun i j hij ↦ hu hij)
          fun i ↦ (u i).2

end TopComb.RiemannianCurvature
