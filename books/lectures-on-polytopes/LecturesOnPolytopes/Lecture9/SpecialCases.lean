module

public import TopComb.FiberPolytopes.SpecialCases

/-!
# Lecture 9: simple fiber polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 9.2, p. 299.

The measure `μ` is any Haar measure, for instance the volume. The barycenter of `Q` is
`⨍ x in Q, x ∂μ`.
-/

public section

open MeasureTheory Module Set Convex TopComb.FiberPolytopes TopComb.Polytopes
  TopComb.Subdivisions

namespace LecturesOnPolytopes

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The case that `Q` is a point** (p. 299): the fiber polytope is `P`. -/
theorem page_299_point [Subsingleton E] {P : Set V} (hP : P.Nonempty) (π : V →ₗ[ℝ] E) :
    fiberPolytope μ P π = P :=
  fiberPolytope_eq_self μ hP π

/-- **The case of a product** (p. 299): the fiber polytope of the projection `R × Q → Q` is
`R × {q₀}` with the barycenter `q₀` of `Q`. -/
theorem page_299_product {R : Set W} {Q : Set E} (hR : IsPolytope R) (hne : R.Nonempty)
    (hQ : IsPolytope Q) (hint : (interior Q).Nonempty) :
    fiberPolytope μ (R ×ˢ Q) (LinearMap.snd ℝ W E) = R ×ˢ {⨍ x in Q, x ∂μ} :=
  fiberPolytope_prod μ hR hne hQ hint

/-- **The case `P = Q`** (p. 299): the fiber polytope is the barycenter of `Q`. -/
theorem page_299_identity {Q : Set E} (hQ : IsPolytope Q) :
    fiberPolytope μ Q LinearMap.id = {⨍ x in Q, x ∂μ} :=
  fiberPolytope_id μ hQ

/-- **The case `dim P = dim Q`** (p. 299): the fiber polytope is the point of `P` over the
barycenter of `Q`. -/
theorem page_299_equal_dimension {ι : Type*} [Fintype ι] {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (hd : affineDim (convexHull ℝ (range p)) = finrank ℝ E) :
    ∃ v ∈ convexHull ℝ (range p), π v = ⨍ x in π '' convexHull ℝ (range p), x ∂μ ∧
      fiberPolytope μ (convexHull ℝ (range p)) π = {v} :=
  exists_fiberPolytope_eq_singleton μ ha hd

/-- **The case `dim P = dim Q + 1`** (p. 299): the fiber polytope is an edge `[s, t]` over the
barycenter of `Q`. -/
theorem page_299_edge {ι : Type*} [Fintype ι] {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤)
    (hd : affineDim (convexHull ℝ (range p)) = finrank ℝ E + 1) :
    ∃ s t, s ≠ t ∧ fiberPolytope μ (convexHull ℝ (range p)) π = segment ℝ s t ∧
      π s = ⨍ x in π '' convexHull ℝ (range p), x ∂μ ∧
        π t = ⨍ x in π '' convexHull ℝ (range p), x ∂μ := by
  obtain ⟨s, t, hst, h⟩ := exists_fiberPolytope_eq_segment μ ha hd
  have hP : IsCompact (convexHull ℝ (range p)) := isCompact_convexHull_range p
  exact ⟨s, t, hst, h,
    map_eq_average_of_mem_fiberPolytope μ hP (h.symm ▸ left_mem_segment ℝ s t),
    map_eq_average_of_mem_fiberPolytope μ hP (h.symm ▸ right_mem_segment ℝ s t)⟩

/-- **The ends of the edge** (p. 299). Let `P` have full dimension in `E × ℝ`, and let `π` be the
projection to `E`. The ends of the fiber polytope are the averages of the sections whose graphs
are the union of the lower faces and the union of the upper faces of `P`. -/
theorem page_299_lower_upper {P : Set (E × ℝ)} (hP : IsPolytope P) (hint : (interior P).Nonempty) :
    (fun x => (x, lowerEnvelope P x)) '' (Prod.fst '' P) = ⋃₀ {F | IsLowerFace P F} ∧
      (fun x => (x, upperEnvelope P x)) '' (Prod.fst '' P) = ⋃₀ {F | IsUpperFace P F} ∧
        fiberPolytope μ P (LinearMap.fst ℝ E ℝ) =
          segment ℝ (⨍ x in Prod.fst '' P, (x, lowerEnvelope P x) ∂μ)
            (⨍ x in Prod.fst '' P, (x, upperEnvelope P x) ∂μ) ∧
          ⨍ x in Prod.fst '' P, (x, lowerEnvelope P x) ∂μ ≠
            ⨍ x in Prod.fst '' P, (x, upperEnvelope P x) ∂μ :=
  ⟨graph_lowerEnvelope hP, graph_upperEnvelope hP, fiberPolytope_fst_eq_segment μ hP hint⟩

end LecturesOnPolytopes
