import RandomThresholds.GraphTransport
import RandomThresholds.ConditionalLinkLaw
import TopComb.Probability.RandomGraph.Spectral

open Finset Filter Topology Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.LinkRayleigh
open SpectralSection TopComb.Spectral

abbrev Link {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :=
  G.induce (↑(neighborLabels G r) : Set (Fin n))

theorem triangleWeight_eq_link {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (u v : (↑(neighborLabels G r) : Set (Fin n))) :
    graphTriangleWeight G r u v = if (Link G r).Adj u v then 1 else 0 := by
  have hu := (mem_neighborLabels _ _ _).mp u.property
  have hv := (mem_neighborLabels _ _ _).mp v.property
  simp [graphTriangleWeight,hu,hv,Link]

theorem triangleWeight_zero_left {n : ℕ} (G : SimpleGraph (Fin n)) (r u v : Fin n)
    (hu : u ∉ neighborLabels G r) : graphTriangleWeight G r u v = 0 := by
  have h : ¬ G.Adj r u := fun h => hu ((mem_neighborLabels _ _ _).mpr h)
  simp [graphTriangleWeight,h]

theorem triangleWeight_zero_right {n : ℕ} (G : SimpleGraph (Fin n)) (r u v : Fin n)
    (hv : v ∉ neighborLabels G r) : graphTriangleWeight G r u v = 0 := by
  rw [graphTriangleWeight_tail_swap]
  exact triangleWeight_zero_left G r _ _ hv

theorem link_degree {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (u : (↑(neighborLabels G r) : Set (Fin n))) :
    vertexWeight (graphTriangleWeight G r) u = deg (Link G r) u := by
  unfold vertexWeight deg
  calc
    _ = ∑ v ∈ neighborLabels G r, graphTriangleWeight G r u v := by
      symm
      exact sum_subset (subset_univ _) (fun i _ hi => triangleWeight_zero_right G r _ _ hi)
    _ = ∑ v : (↑(neighborLabels G r) : Set (Fin n)), graphTriangleWeight G r u v :=
      (Finset.sum_subtype _ (fun _ => Iff.rfl) _)
    _ = _ := sum_congr rfl fun v _ => triangleWeight_eq_link G r u v

theorem link_degree_zero {n : ℕ} (G : SimpleGraph (Fin n)) (r u : Fin n)
    (hu : u ∉ neighborLabels G r) : vertexWeight (graphTriangleWeight G r) u = 0 :=
  sum_eq_zero fun v _ => triangleWeight_zero_left G r u v hu

theorem link_mean {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (f : Fin n → ℝ) :
    weightedMeanNum (graphTriangleWeight G r) f =
      ∑ u : (↑(neighborLabels G r) : Set (Fin n)), deg (Link G r) u * f u := by
  unfold weightedMeanNum
  calc
    _ = ∑ u ∈ neighborLabels G r, vertexWeight (graphTriangleWeight G r) u * f u := by
      symm
      apply sum_subset (subset_univ _)
      intro u _ hu
      rw [link_degree_zero G r u hu,zero_mul]
    _ = ∑ u : (↑(neighborLabels G r) : Set (Fin n)), vertexWeight (graphTriangleWeight G r) u * f u :=
      (Finset.sum_subtype _ (fun _ => Iff.rfl) _)
    _ = _ := sum_congr rfl fun u _ => by rw [link_degree]

theorem link_norm {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (f : Fin n → ℝ) :
    weightedNormSq (graphTriangleWeight G r) f =
      degNormSq (Link G r) (fun u => f u) := by
  unfold weightedNormSq degNormSq
  calc
    _ = ∑ u ∈ neighborLabels G r, vertexWeight (graphTriangleWeight G r) u * f u^2 := by
      symm
      apply sum_subset (subset_univ _)
      intro u _ hu
      rw [link_degree_zero G r u hu,zero_mul]
    _ = ∑ u : (↑(neighborLabels G r) : Set (Fin n)), vertexWeight (graphTriangleWeight G r) u * f u^2 :=
      (Finset.sum_subtype _ (fun _ => Iff.rfl) _)
    _ = _ := sum_congr rfl fun u _ => by rw [link_degree]

theorem link_adjForm {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (f : Fin n → ℝ) :
    SpectralSection.energy (graphTriangleWeight G r) f =
      adjForm (Link G r) (fun u => f u) := by
  unfold SpectralSection.energy adjForm
  have inner (u : Fin n) : (∑ v, graphTriangleWeight G r u v * f u*f v) =
      ∑ v : (↑(neighborLabels G r) : Set (Fin n)), graphTriangleWeight G r u v * f u*f v := by
    calc
      _ = ∑ v ∈ neighborLabels G r, graphTriangleWeight G r u v * f u*f v := by
        symm
        apply sum_subset (subset_univ _)
        intro v _ hv
        rw [triangleWeight_zero_right G r u v hv,zero_mul,zero_mul]
      _ = _ := (Finset.sum_subtype _ (fun _ => Iff.rfl) _)
  calc
    _ = ∑ u ∈ neighborLabels G r, ∑ v, graphTriangleWeight G r u v * f u*f v := by
      symm
      apply sum_subset (subset_univ _)
      intro u _ hu
      exact sum_eq_zero fun v _ => by rw [triangleWeight_zero_left G r u v hu,zero_mul,zero_mul]
    _ = ∑ u : (↑(neighborLabels G r) : Set (Fin n)), ∑ v, graphTriangleWeight G r u v * f u*f v :=
      (Finset.sum_subtype _ (fun _ => Iff.rfl) _)
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [inner]
      apply sum_congr rfl
      intro v _
      rw [triangleWeight_eq_link]
      split <;> simp

/-- The variational gap of the genuine induced link is precisely the
    needed degree-centered upper Rayleigh inequality, including ambient
    vertices outside the link which have zero weight. -/
theorem graphLinkRayleigh_of_gap {n : ℕ} (G : SimpleGraph (Fin n)) (lam : ℝ)
    (h : ∀ r, HasGap (Link G r) (1-lam)) : GraphLinkRayleigh G lam := by
  intro r f hf
  rw [link_mean] at hf
  rw [link_adjForm,link_norm]
  have hh := h r (fun u => f u) hf
  rw [TopComb.Spectral.energy_eq] at hh
  linarith

/-- Conditional link gap failure bound follows from the exact fresh
    internal-edge law, without treating a random neighborhood as fixed. -/
theorem conditional_link_gap_bound {n : ℕ} (p : unitInterval) (r : Fin n)
    (A : Finset (Sym2 (Fin n))) (hA : A ⊆ rootStarTests r)
    (hpos : (flagGraphLaw n p) {G | observedEdges (rootStarTests r) G=A} ≠ 0)
    (lam ε : ℝ)
    (hbound : (SimpleGraph.binomialRandom (Fin (observedRootNeighbors r A).card) p).real
      {G | ¬ HasGap G (1-lam)} ≤ ε) :
    (cond (flagGraphLaw n p) {G | observedEdges (rootStarTests r) G=A}).real
      {G | ¬ HasGap (G.induce (↑(observedRootNeighbors r A) : Set (Fin n))) (1-lam)} ≤ ε := by
  let S := observedRootNeighbors r A
  let e : Fin S.card ≃ (↑S : Set (Fin n)) := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin S.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ i, f i ∈ observedRootNeighbors r A := fun i => (e i).property
  let μ := cond (flagGraphLaw n p) {G | observedEdges (rootStarTests r) G=A}
  have hsub : {G : SimpleGraph (Fin n) | ¬ HasGap (G.induce (↑S : Set (Fin n))) (1-lam)} ⊆
      (fun G : SimpleGraph (Fin n) => G.comap f) ⁻¹' {H | ¬ HasGap H (1-lam)} := by
    intro G hG
    change ¬ HasGap (G.comap f) (1-lam)
    intro hh
    exact hG (TopComb.Spectral.hasGap_of_comap_equiv _ e hh)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [← map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  rw [show μ.map (fun G : SimpleGraph (Fin n) => G.comap f) = _ from conditional_rootLink_law p r A hA hpos f hf]
  exact hbound

/-- All potential root neighborhoods whose sizes lie in the specified
    good range are handled by the same conditional probability bound. -/
theorem link_gap_failure_good {n : ℕ} (p : unitInterval) (r : Fin n) (lam ε : ℝ)
    (good : ℕ → Prop) (hε : 0≤ε)
    (h : ∀ m, good m → (SimpleGraph.binomialRandom (Fin m) p).real
      {G | ¬ HasGap G (1-lam)} ≤ ε) :
    (flagGraphLaw n p).real {G | good (neighborLabels G r).card ∧ ¬ HasGap (Link G r) (1-lam)} ≤ ε := by
  have hh := observed_conditional_event_bound p (rootStarTests r)
    (fun A => {G | ¬ HasGap (G.induce (↑(observedRootNeighbors r A) : Set (Fin n))) (1-lam)})
    (fun A => good (observedRootNeighbors r A).card) ε hε
    (fun A hA hg hp => conditional_link_gap_bound p r A hA hp lam ε (h _ hg))
  have he (G : SimpleGraph (Fin n)) : HasGap (G.induce (↑(observedRootNeighbors r
      (observedEdges (rootStarTests r) G)) : Set (Fin n))) (1-lam) ↔
      HasGap (Link G r) (1-lam) :=
    Iff.of_eq (congrArg (fun S : Finset (Fin n) => HasGap (G.induce (↑S : Set (Fin n))) (1-lam))
      (observedRootNeighbors_eq r G))
  simpa only [observedRootNeighbors_eq,Set.mem_ofPred_eq,he] using hh

theorem all_link_gap_failure_good {n : ℕ} (p : unitInterval) (lam ε : ℝ)
    (good : ℕ → Prop) (hε : 0≤ε)
    (h : ∀ m, good m → (SimpleGraph.binomialRandom (Fin m) p).real
      {G | ¬ HasGap G (1-lam)} ≤ ε) :
    (flagGraphLaw n p).real {G | (∀ r, good (neighborLabels G r).card) ∧ ¬ GraphLinkRayleigh G lam} ≤
      n*ε := by
  let E := fun r : Fin n => {G : SimpleGraph (Fin n) | good (neighborLabels G r).card ∧
    ¬ HasGap (Link G r) (1-lam)}
  have hsub : {G : SimpleGraph (Fin n) | (∀ r, good (neighborLabels G r).card) ∧
     ¬ GraphLinkRayleigh G lam} ⊆ ⋃ r, E r := by
    rintro G ⟨hg,hb⟩
    have he : ¬ ∀ r, HasGap (Link G r) (1-lam) := fun ha => hb (graphLinkRayleigh_of_gap G lam ha)
    push Not at he
    obtain ⟨r,hr⟩ := he
    exact Set.mem_iUnion.mpr ⟨r,hg r,hr⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ _r : Fin n, ε := sum_le_sum fun r _ => link_gap_failure_good p r lam ε good hε h
    _ = _ := by simp [nsmul_eq_mul]

end RandomThresholds.LinkRayleigh
