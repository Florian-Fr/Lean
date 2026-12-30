module

public import TopComb.Probability.RandomGraph.NewmanFlagHomology

/-!
# The probability that a random flag complex collapses below dimension `d`

A complex is `d`-collapsible in the sense used here if a sequence of elementary collapses leads to
a complex of dimension less than `d` (`CollapsesBelow`). For `d ≥ 2`, `0 < a < γ_d` and
`p = (a/n)^(1/d)`, the probability that the flag complex of `G(n, p)` has this property converges
to `exp(-λ)` with `λ = a^(2(d+1)) / (2^(d+1) (d+1)!)`
(`tendsto_newman_first_phase_collapsesBelow`). With high probability the property is equivalent to
the absence of copies of the boundary of the `(d+1)`-dimensional cross-polytope
(`whp_newman_first_phase_collapsesBelow_iff`).
-/

@[expose] public section
noncomputable section

open Set Finset Function SimpleGraph TopComb.SetChain
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal

namespace TopComb.RandomGraph

/-- A complex collapses, by elementary collapses, to a complex of dimension less than `d`. -/
def CollapsesBelow {α : Type*} (d : ℕ) (K : PreAbstractSimplicialComplex α) : Prop :=
  ∃ L : PreAbstractSimplicialComplex α, K.CollapsesTo L ∧ ∀ s ∈ L, s.card ≤ d

/-- The parameter of the limit distribution. -/
theorem crossPoissonMean_eq (a : ℝ) (d : ℕ) :
    crossPoissonMean a d = a ^ (2 * (d + 1)) / (2 ^ (d + 1) * (d + 1).factorial) := by
  rw [crossPoissonMean]
  push_cast
  rfl

/-- For a finite graph whose flag complex has an almost collapse and whose copies of the
boundary of the cross-polytope are vertex-disjoint with maximal facets, the flag complex collapses
to a complex of dimension less than `d` if and only if there are no copies. -/
theorem graph_collapsesBelow_iff {V : Type} [Fintype V] [LinearOrder V] {d : ℕ} (hd : 0 < d)
    (G : SimpleGraph V) (h : AlmostHighCollapsible d (allCliqueFaces G))
    (hclean : ∀ f g : CrossVertex d ↪ V, CrossCopy G f → CrossCopy G g →
      crossEdges f ≠ crossEdges g → Disjoint (crossSupport f) (crossSupport g))
    (hmax : ∀ f : CrossVertex d ↪ V, CrossCopy G f → ∀ c w,
      w ∉ crosspolytopeFacet f c → ¬ ∀ u ∈ crosspolytopeFacet f c, G.Adj w u) :
    CollapsesBelow d G.cliqueComplex.toPreAbstractSimplicialComplex ↔ crossCount d G = 0 := by
  constructor
  · rintro ⟨L, hL, hcard⟩
    by_contra hn
    obtain ⟨E, hE⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn)
    obtain ⟨-, hb⟩ := graph_homology_of_almostHighCollapsible hd G h hclean hmax ℤ
    choose rep hrep using exists_crossEdges_eq (d := d) (G := G)
    obtain ⟨b, hb⟩ := hb rep hrep
    have hne := b.ne_zero ⟨E, hE⟩
    rw [hb] at hne
    apply hne
    rw [crossClass, homClass_eq_zero_iff.2, map_zero]
    exact mem_boundaries_of_collapsesTo hL hcard le_rfl (crossCycle_mem_cycles ℤ _
      (crosspolytopeFacet_mem_cxFaces (crossCopy_of_mem_crossCopies ((hrep _).symm ▸ hE))))
  · intro h0
    obtain ⟨L, hL, ⟨B, _, hB⟩, -⟩ :=
      graph_collapses_to_disjoint_crosspolytope_of_clean hd G h hclean hmax
    refine ⟨L, hL, fun s hs => ?_⟩
    by_contra hn
    obtain ⟨f, hf, c, rfl⟩ := (hB s (by omega)).1 hs
    have hfG : CrossCopy G f := crossCopy_of_all_facets f fun b =>
      (G.mem_cliqueComplex_iff.1 (hL.le ((hB _ (by
        rw [crosspolytopeFacet_card]; omega)).2 ⟨f, hf, b, rfl⟩))).2
    have := crossEdges_mem_crossCopies hfG
    rw [Finset.card_eq_zero.1 h0] at this
    simp at this

/-- In the subcritical phase, with high probability the flag complex collapses to a complex of
dimension less than `d` if and only if it contains no copy of the boundary of the
`(d+1)`-dimensional cross-polytope. -/
theorem whp_newman_first_phase_collapsesBelow_iff {d : ℕ} {a : ℝ}
    (hd : 2 ≤ d) (ha : 0 < a) (hsub : a < peelingThreshold d) :
    WHP (criticalEdgeProb a d) (fun _ G =>
      CollapsesBelow d G.cliqueComplex.toPreAbstractSimplicialComplex ↔ crossCount d G = 0) := by
  apply ((whp_newman_first_phase hd ha hsub).and
    (whp_cross_copies_clean_critical ha.le (by omega))).mono
  intro n G h
  exact graph_collapsesBelow_iff (by omega) G h.1 h.2.1 h.2.2.2

/-- Two events that agree with high probability have the same limit of probabilities. -/
theorem tendsto_real_of_whp_iff {p : ℕ → unitInterval} {P Q : ∀ n, SimpleGraph (Fin n) → Prop}
    (h : WHP p fun n G => (P n G ↔ Q n G)) {r : ℝ}
    (hQ : Tendsto (fun n => (G(Fin n, p n)).real {G | Q n G}) atTop (𝓝 r)) :
    Tendsto (fun n => (G(Fin n, p n)).real {G | P n G}) atTop (𝓝 r) := by
  have he := whp_iff_tendsto_zero.1 h
  have hle : ∀ {A B : ∀ n, SimpleGraph (Fin n) → Prop},
      (∀ n G, (P n G ↔ Q n G) → A n G → B n G) → ∀ n,
      (G(Fin n, p n)).real {G | A n G} ≤ (G(Fin n, p n)).real {G | B n G} +
        (G(Fin n, p n)).real {G | ¬ (P n G ↔ Q n G)} := by
    intro A B hAB n
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro G hG
    by_cases hPQ : P n G ↔ Q n G
    · exact Or.inl (hAB n G hPQ hG)
    · exact Or.inr hPQ
  have hlo := hQ.sub he
  have hhi := hQ.add he
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun n => by linarith [hle (A := Q) (B := P) (fun _ _ h' => h'.2) n])
    (hle fun _ _ h' => h'.1)

/-- **Collapsibility in the subcritical phase.** For `d ≥ 2`, `0 < a < γ_d` and
`p = (a/n)^(1/d)`, the probability that the flag complex of `G(n, p)` collapses to a complex of
dimension less than `d` converges to `exp(-λ)` with `λ = a^(2(d+1)) / (2^(d+1) (d+1)!)`. -/
theorem tendsto_newman_first_phase_collapsesBelow {d : ℕ} {a : ℝ}
    (hd : 2 ≤ d) (ha : 0 < a) (hsub : a < peelingThreshold d) :
    Tendsto (fun n : ℕ => (G(Fin n, criticalEdgeProb a d n)).real
        {G | CollapsesBelow d G.cliqueComplex.toPreAbstractSimplicialComplex}) atTop
      (𝓝 (Real.exp (-(a ^ (2 * (d + 1)) / (2 ^ (d + 1) * (d + 1).factorial))))) := by
  refine tendsto_real_of_whp_iff (whp_newman_first_phase_collapsesBelow_iff hd ha hsub) ?_
  have h := tendsto_crossCount_poissonMeasure_mass ha.le (by omega : 0 < d) 0
  have h0 := poissonMeasure_real_singleton
    (⟨crossPoissonMean a d, crossPoissonMean_nonneg ha.le d⟩ : ℝ≥0) 0
  rw [← crossPoissonMean_eq]
  convert h using 2
  refine Eq.trans ?_ h0.symm
  rw [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rfl

end TopComb.RandomGraph
