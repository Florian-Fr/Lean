module

public import TopComb.PolytopeSections.SectionDegrees
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.MvPolynomial
import TopComb.Polytopes.InteriorPoints

/-!
# Continuity of integrals over hyperplane sections

Let `P` be a polytope of dimension `d` in `EuclideanSpace ℝ (Fin d)` and `f` a polynomial.

* `TopComb.PolytopeSections.continuousWithinAt_sectionIntegral`: the integral of `f` over the
  section by `{x | ⟪u, x⟫ = β}`, as a function of `(u, β)` with `‖u‖ = 1`, is continuous at each
  hyperplane that contains no facet of `P`.
* `TopComb.PolytopeSections.exists_sectionIntegral_eq_div_of_mem_closure`: the formula
  `p(u, β) / Q(u)` for the integral over the sections with fixed vertex signs holds also for the
  limits `(u, β)` of these hyperplanes with `Q(u) ≠ 0`, if the hyperplane contains no facet of `P`.

For the continuity the hyperplanes are moved to one fixed hyperplane by a rotation and a
translation that depend continuously on `(u, β)`. The integrands converge at all points that are not
in the boundary of `P`, and the boundary meets the fixed hyperplane in a set of measure zero.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Remark 2.6.
-/

public section

open Set Convex MeasureTheory Measure Module Filter Topology TopComb.Polytopes
open scoped RealInnerProductSpace

namespace TopComb.PolytopeSections

/-! ### Rotations -/

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rotation that takes the unit vector `u₀` to the unit vector `u ≠ -u₀`, as a product of two
reflections. -/
private noncomputable def rotationTo (u₀ u : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ u₀)ᗮ.reflection.trans (ℝ ∙ (-u₀ - u))ᗮ.reflection

private theorem rotationTo_self_left {u₀ u : E} (h : ‖u₀‖ = ‖u‖) : rotationTo u₀ u u₀ = u := by
  rw [rotationTo, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  exact Submodule.reflection_sub (by rwa [norm_neg])

private theorem rotationTo_apply (u₀ u x : E) : rotationTo u₀ u x =
    -(2 • (⟪-u₀ - u, (ℝ ∙ u₀)ᗮ.reflection x⟫ / ‖-u₀ - u‖ ^ 2) • (-u₀ - u) -
      (ℝ ∙ u₀)ᗮ.reflection x) := by
  rw [rotationTo, LinearIsometryEquiv.trans_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  rfl

private theorem rotationTo_refl (u₀ x : E) : rotationTo u₀ u₀ x = x := by
  have h : (ℝ ∙ (-u₀ - u₀)) = ℝ ∙ u₀ := by
    rw [show -u₀ - u₀ = (-2 : ℝ) • u₀ by module]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) u₀
  simp only [rotationTo, LinearIsometryEquiv.trans_apply, h, Submodule.reflection_reflection]

private theorem continuousAt_rotationTo {u₀ : E} (h : u₀ ≠ 0) (x : E) (c : ℝ) :
    ContinuousAt (fun q : E × ℝ => rotationTo u₀ q.1 (x + (q.2 - c) • u₀)) (u₀, c) := by
  simp only [rotationTo_apply]
  have h1 : ‖-u₀ - u₀‖ ^ 2 ≠ 0 := by
    rw [show -u₀ - u₀ = (-2 : ℝ) • u₀ by module]
    simp [norm_smul, h]
  have h2 : Continuous fun q : E × ℝ => (ℝ ∙ u₀)ᗮ.reflection (x + (q.2 - c) • u₀) :=
    (LinearIsometryEquiv.continuous _).comp (by fun_prop)
  have h3 : ContinuousAt (fun q : E × ℝ => ⟪-u₀ - q.1, (ℝ ∙ u₀)ᗮ.reflection
      (x + (q.2 - c) • u₀)⟫ / ‖-u₀ - q.1‖ ^ 2) (u₀, c) :=
    ContinuousAt.div (Continuous.inner (by fun_prop) h2).continuousAt (by fun_prop) h1
  have h4 : ContinuousAt (fun q : E × ℝ => -u₀ - q.1) (u₀, c) := by fun_prop
  exact (((h3.smul h4).const_smul (2 : ℕ)).sub h2.continuousAt).neg

end Rotation

/-! ### Continuity -/

section Continuity

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A hyperplane that contains no facet of `P` meets the boundary of `P` in a set of measure
zero. -/
theorem euclideanHausdorffMeasure_hyperplane_inter_frontier (hP : IsPolytope P)
    (hd : affineDim P = d) {u : E} {β : ℝ}
    (h : ∀ F, IsFacet P F → ¬F ⊆ {x | ⟪u, x⟫ = β}) :
    μHE[d - 1] ({x | ⟪u, x⟫ = β} ∩ frontier P) = 0 := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  have hint : (interior P).Nonempty := by
    rw [hP.convex.interior_nonempty_iff_affineSpan_eq_top,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hne),
      direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq (by rw [← affineDim_def, hd, finrank_euclideanSpace_fin])
  rw [frontier_eq_sUnion_facets hP hint, sUnion_eq_biUnion, inter_iUnion₂]
  refine (measure_biUnion_null_iff (finite_facets hP).countable).2 fun F hF => ?_
  rcases ({x | ⟪u, x⟫ = β} ∩ F).eq_empty_or_nonempty with h0 | h0
  · rw [h0, measure_empty]
  have h1 : {x | ⟪u, x⟫ = β} ∩ F = {x ∈ F | innerₗ E u x = β} := inter_comm _ _
  rw [h1] at h0 ⊢
  refine euclideanHausdorffMeasure_eq_zero_of_affineDim_lt ?_
  have h2 := affineDim_section_lt (hP.of_isFace hF.1) h0 (not_subset.1 (h F hF))
  have h3 := affineDim_lt_of_isFace_ne hP.convex hF.1 hF.2.1 hF.2.2.1
  omega

/-- The section integral as an integral over a fixed hyperplane. -/
private theorem sectionIntegral_eq_integral_rotationTo (hP : IsCompact P) {u₀ u : E}
    (hu₀ : ‖u₀‖ = 1) (hu : ‖u‖ = 1) (β₀ β : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    sectionIntegral P u β f = ∫ y in {x | ⟪u₀, x⟫ = β₀},
      P.indicator (fun x : E => MvPolynomial.eval x.ofLp f)
        (rotationTo u₀ u (y + (β - β₀) • u₀)) ∂μHE[d - 1] := by
  let e : E ≃ᵢ E := (IsometryEquiv.addRight ((β - β₀) • u₀)).trans (rotationTo u₀ u).toIsometryEquiv
  have h1 : e ⁻¹' {x | ⟪u, x⟫ = β} = {x | ⟪u₀, x⟫ = β₀} := by
    ext y
    change ⟪u, rotationTo u₀ u (y + (β - β₀) • u₀)⟫ = β ↔ ⟪u₀, y⟫ = β₀
    have h2 := (rotationTo u₀ u).inner_map_map u₀ (y + (β - β₀) • u₀)
    rw [rotationTo_self_left (hu₀.trans hu.symm)] at h2
    rw [h2, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀]
    constructor <;> intro h <;> linarith
  rw [sectionIntegral, inter_comm, ← setIntegral_indicator hP.measurableSet, ← h1]
  exact ((e.measurePreserving_euclideanHausdorffMeasure (d - 1)).setIntegral_preimage_emb
    e.toHomeomorph.measurableEmbedding _ _).symm

/-- **Continuity of the integrals over sections**: the integral of the polynomial `f` over the
section of the polytope `P` of full dimension by the hyperplane `{x | ⟪u, x⟫ = β}`, `‖u‖ = 1`, is
continuous in `(u, β)` at each hyperplane that contains no facet of `P`. -/
theorem continuousWithinAt_sectionIntegral (hP : IsPolytope P) (hd : affineDim P = d)
    (f : MvPolynomial (Fin d) ℝ) {u₀ : E} {β₀ : ℝ} (hu₀ : ‖u₀‖ = 1)
    (h : ∀ F, IsFacet P F → ¬F ⊆ {x | ⟪u₀, x⟫ = β₀}) :
    ContinuousWithinAt (fun q : E × ℝ => sectionIntegral P q.1 q.2 f) {q | ‖q.1‖ = 1}
      (u₀, β₀) := by
  have hf : Continuous fun x : E => MvPolynomial.eval x.ofLp f :=
    (MvPolynomial.continuous_eval f).comp (PiLp.continuous_ofLp 2 fun _ => ℝ)
  have h0 : u₀ ≠ 0 := fun h0 => by simp [h0] at hu₀
  obtain ⟨r, hr⟩ := hP.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨M, hM⟩ := hP.isCompact.exists_bound_of_continuousOn hf.continuousOn
  let S : Set E := Metric.closedBall 0 (r + 1)
  have hH : MeasurableSet {x : E | ⟪u₀, x⟫ = β₀} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  refine ContinuousWithinAt.congr (f := fun q : E × ℝ => ∫ y in {x | ⟪u₀, x⟫ = β₀},
      P.indicator (fun x : E => MvPolynomial.eval x.ofLp f)
        (rotationTo u₀ q.1 (y + (q.2 - β₀) • u₀)) ∂μHE[d - 1]) ?_
    (fun q hq => sectionIntegral_eq_integral_rotationTo hP.isCompact hu₀ hq β₀ q.2 f)
    (sectionIntegral_eq_integral_rotationTo hP.isCompact hu₀ hu₀ β₀ β₀ f)
  refine continuousWithinAt_of_dominated (bound := S.indicator fun _ => |M|) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun q => Measurable.aestronglyMeasurable ?_
    exact (hf.measurable.indicator hP.isCompact.measurableSet).comp
      ((LinearIsometryEquiv.continuous _).comp (by fun_prop)).measurable
  · have h1 : ∀ᶠ q : E × ℝ in 𝓝 (u₀, β₀), |q.2 - β₀| < 1 := by
      have : Continuous fun q : E × ℝ => |q.2 - β₀| := by fun_prop
      exact this.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [nhdsWithin_le_nhds h1] with q hq
    refine Eventually.of_forall fun y => ?_
    by_cases hy : rotationTo u₀ q.1 (y + (q.2 - β₀) • u₀) ∈ P
    · have h2 := hr hy
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] at h2
      have h3 : y ∈ S := by
        rw [mem_closedBall_zero_iff]
        calc ‖y‖ = ‖(y + (q.2 - β₀) • u₀) - (q.2 - β₀) • u₀‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖y + (q.2 - β₀) • u₀‖ + ‖(q.2 - β₀) • u₀‖ := norm_sub_le _ _
          _ ≤ r + 1 := add_le_add h2 (by rw [norm_smul, hu₀, mul_one]; exact hq.le)
      rw [indicator_of_mem hy, indicator_of_mem h3]
      exact (hM _ hy).trans (le_abs_self M)
    · rw [indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg M) y
  · rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    have h1 := euclideanHausdorffMeasure_lt_top_of_isBounded hu₀ (β := β₀)
      (Metric.isBounded_closedBall.subset (inter_subset_left (s := S))) inter_subset_right
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.ne
  · rw [ae_restrict_iff' hH]
    have h1 := euclideanHausdorffMeasure_hyperplane_inter_frontier hP hd h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy hyH
    have hy : y ∉ frontier P := fun h2 => hy ⟨hyH, h2⟩
    have h2 := continuousAt_rotationTo h0 y β₀
    have h3 : rotationTo u₀ u₀ (y + (β₀ - β₀) • u₀) = y := by
      rw [sub_self, zero_smul, add_zero, rotationTo_refl]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp
      (g := P.indicator fun x : E => MvPolynomial.eval x.ofLp f) ?_ h2)
    simp only [h3]
    exact hf.continuousOn.continuousAt_indicator hy

/-- If the integrals over the sections by the hyperplanes with parameters in a set `T` are given by
a continuous function `g`, then the same holds for each hyperplane with parameters in the closure of
`T` that contains no facet of `P`. -/
theorem sectionIntegral_eq_of_mem_closure (hP : IsPolytope P) (hd : affineDim P = d)
    (f : MvPolynomial (Fin d) ℝ) {T : Set (E × ℝ)} {g : E × ℝ → ℝ} (hT : ∀ q ∈ T, ‖q.1‖ = 1)
    (hg : ∀ q ∈ T, sectionIntegral P q.1 q.2 f = g q) {q : E × ℝ} (hq : q ∈ closure T)
    (hF : ∀ F, IsFacet P F → ¬F ⊆ {x | ⟪q.1, x⟫ = q.2}) (hc : ContinuousAt g q) :
    sectionIntegral P q.1 q.2 f = g q := by
  have h1 : ‖q.1‖ = 1 := closure_minimal (t := {q : E × ℝ | ‖q.1‖ = 1}) hT
    (isClosed_eq (by fun_prop) continuous_const) hq
  have h2 := (continuousWithinAt_sectionIntegral hP hd f h1 hF).mono hT
  have := mem_closure_iff_nhdsWithin_neBot.1 hq
  exact tendsto_nhds_unique_of_eventuallyEq h2 (hc.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hg)

/-- **The formula on the closure of a chamber** (compare Remark 2.6 of arXiv:2304.14239). Let `s` be
a vector of signs of the vertices of `P` and let `p` and `Q` be the polynomials of
`exists_sectionIntegral_eq_div`. The integral of `f` over the section by `{x | ⟪u, x⟫ = β}` is
`p(u, β) / Q(u)` for all pairs `(u, β)` in the closure of the set of the pairs with `‖u‖ = 1` and
the vertex signs `s` for which `Q(u) ≠ 0` and the hyperplane contains no facet of `P`. For the pairs
of this set the formula holds without the condition on facets. -/
theorem exists_sectionIntegral_eq_div_of_mem_closure (hP : IsPolytope P) (hd : affineDim P = d)
    (s : P.extremePoints ℝ → SignType) (f : MvPolynomial (Fin d) ℝ) :
    ∃ p : MvPolynomial (Option (Fin d)) ℝ,
      p.totalDegree ≤ (sectionDenominator P s (f.totalDegree + d - 1)).totalDegree + 1 ∧
      ∀ (u : E) (β : ℝ),
        (u, β) ∈ closure {q : E × ℝ | ‖q.1‖ = 1 ∧ vertexSigns P (innerₗ E q.1) q.2 = s} →
        ((‖u‖ = 1 ∧ vertexSigns P (innerₗ E u) β = s) ∨
          (∀ F, IsFacet P F → ¬F ⊆ {x | ⟪u, x⟫ = β}) ∧
          MvPolynomial.eval u.ofLp (sectionDenominator P s (f.totalDegree + d - 1)) ≠ 0) →
        sectionIntegral P u β f =
          MvPolynomial.eval (fun o : Option (Fin d) => o.elim β u.ofLp) p /
            MvPolynomial.eval u.ofLp (sectionDenominator P s (f.totalDegree + d - 1)) := by
  obtain ⟨p, hp, h⟩ := exists_sectionIntegral_eq_div hP hd s f
  refine ⟨p, hp, fun u β hu hor => ?_⟩
  rcases hor with ⟨h1, h2⟩ | ⟨hF, hQ⟩
  · exact h u β h1 h2
  generalize sectionDenominator P s (f.totalDegree + d - 1) = Q at h hQ ⊢
  refine sectionIntegral_eq_of_mem_closure hP hd f (q := (u, β))
    (T := {q : E × ℝ | ‖q.1‖ = 1 ∧ vertexSigns P (innerₗ E q.1) q.2 = s}) (g := fun q : E × ℝ =>
    MvPolynomial.eval (fun o : Option (Fin d) => o.elim q.2 q.1.ofLp) p /
      MvPolynomial.eval q.1.ofLp Q) (fun q hq => hq.1) (fun q hq => h q.1 q.2 hq.1 hq.2) hu hF ?_
  have h1 : Continuous fun (q : E × ℝ) (o : Option (Fin d)) => o.elim q.2 q.1.ofLp := by
    refine continuous_pi fun o => ?_
    cases o
    · exact continuous_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp continuous_fst
  have h2 : Continuous fun q : E × ℝ => q.1.ofLp :=
    (PiLp.continuous_ofLp 2 fun _ => ℝ).comp continuous_fst
  exact ((MvPolynomial.continuous_eval p).comp h1).continuousAt.div
    ((MvPolynomial.continuous_eval Q).comp h2).continuousAt hQ

end Continuity

end TopComb.PolytopeSections
