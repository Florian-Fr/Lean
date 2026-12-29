module

public import TopComb.Convex.OppositePoints

@[expose] public section

/-!
# The Borsuk–Ulam theorem for set-valued maps

An upper semicontinuous map `G` from the sphere `Sⁿ` to the nonempty compact convex subsets of a
space of dimension at most `n` has values at some pair of antipodal points that intersect.

* `BorsukUlam.exists_inter_neg_nonempty`: the theorem for upper hemicontinuous maps with nonempty
  compact convex values.
* `BorsukUlam.exists_inter_neg_nonempty_of_isClosed_graph`: the theorem for maps with closed graph,
  nonempty convex values and all values in one compact set. This is Corollary 3.3 of J. Dibble,
  *Distortion from spheres into Euclidean spaces*, arXiv:2504.02276, a consequence of a theorem of
  A. Granas (1959).
* `upperHemicontinuous_of_isClosed_graph`: maps with closed graph and all values in one compact set
  are upper hemicontinuous.

The map `G` is approximated by continuous maps with values in the convex hulls of the values of `G`
on small balls. The Borsuk–Ulam theorem gives antipodal points with the same value for each
approximation, and a limit point of these points has the required property.
-/

noncomputable section

open Set Metric Module Filter Topology TopComb.Examples

namespace TopComb

/-- A set-valued map with closed graph whose values all lie in one compact set is upper
hemicontinuous. -/
theorem upperHemicontinuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {G : X → Set Y} {K : Set Y} (hK : IsCompact K) (hGK : ∀ x, G x ⊆ K)
    (hG : IsClosed {p : X × Y | p.2 ∈ G p.1}) : UpperHemicontinuous G := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x U hU hx
  have h := (hK.diff hU).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun x y => y ∉ G x) fun y hy =>
      hG.isOpen_compl.mem_nhds fun h : y ∈ G x => hy.2 (hx h)
  filter_upwards [h] with x' hx' y hy
  by_contra hyU
  exact hx' y ⟨hGK x' hy, hyU⟩ hy

namespace BorsukUlam

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open OppositePoints in
/-- **The Borsuk–Ulam theorem for set-valued maps**: an upper hemicontinuous map `G` from `Sⁿ` to
the nonempty compact convex subsets of a space of dimension at most `n` satisfies
`G x ∩ G (-x) ≠ ∅` for some `x`. -/
theorem exists_inter_neg_nonempty (hF : finrank ℝ F ≤ n) {G : Sphere n → Set F}
    (hu : UpperHemicontinuous G) (hne : ∀ x, (G x).Nonempty) (hc : ∀ x, IsCompact (G x))
    (hcv : ∀ x, Convex ℝ (G x)) : ∃ x, (G x ∩ G (-x)).Nonempty := by
  have hstep (k : ℕ) : ∃ (x : Sphere n) (v : F), v ∈ nearHull G (1 / ((k : ℝ) + 1)) x ∧
      v ∈ nearHull G (1 / ((k : ℝ) + 1)) (-x) := by
    obtain ⟨g, hg⟩ := exists_continuous_mem_nearHull hne (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨x, hx⟩ := exists_antipodal_eq_finrank hF g.continuous
    exact ⟨x, g x, hg x, hx ▸ hg (-x)⟩
  choose x v hv hv' using hstep
  obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq x
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨y, ?_⟩
  by_contra hem
  obtain ⟨δ, hδ, hdis⟩ := (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hem)
    ).exists_thickenings (hc y) (hc (-y)).isClosed
  obtain ⟨k, h1, h2⟩ := ((eventually_mem_thickening hu hcv hy hε (fun k => hv (φ k)) hδ).and
    (eventually_mem_thickening hu hcv ((continuous_neg.tendsto y).comp hy) hε
      (fun k => hv' (φ k)) hδ)).exists
  exact disjoint_left.1 hdis h1 h2

/-- **The Borsuk–Ulam theorem for set-valued maps with closed graph** (Corollary 3.3 of
arXiv:2504.02276, after A. Granas): let `G` be a map from `Sⁿ` to the nonempty convex subsets of a
space of dimension at most `n` with closed graph and with all values in a compact set. Then
`G x ∩ G (-x) ≠ ∅` for some `x`. The closed graph is the definition of upper semicontinuity in the
paper, and it implies that the values are closed. -/
theorem exists_inter_neg_nonempty_of_isClosed_graph (hF : finrank ℝ F ≤ n) {G : Sphere n → Set F}
    {K : Set F} (hK : IsCompact K) (hGK : ∀ x, G x ⊆ K)
    (hG : IsClosed {p : Sphere n × F | p.2 ∈ G p.1}) (hne : ∀ x, (G x).Nonempty)
    (hcv : ∀ x, Convex ℝ (G x)) : ∃ x, (G x ∩ G (-x)).Nonempty :=
  exists_inter_neg_nonempty hF (upperHemicontinuous_of_isClosed_graph hK hGK hG) hne
    (fun x => hK.of_isClosed_subset (hG.preimage (Continuous.prodMk_right x)) (hGK x)) hcv

end BorsukUlam

end TopComb
