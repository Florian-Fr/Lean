module

public import TopComb.PolytopeSections.FractionDegrees
public import TopComb.PolytopeSections.HyperplaneSimplexIntegrals
public import TopComb.PolytopeSections.SectionTriangulation
import Mathlib.Topology.Instances.Sign
import Mathlib.Analysis.Convex.PathConnected

/-!
# Integrals over hyperplane sections with fixed vertex signs

Let `P` be a polytope in `E = EuclideanSpace ℝ (Fin d)`. The section of `P` by a hyperplane
`{x | ⟪u, x⟫ = β}` with `‖u‖ = 1` has one labelled triangulation for all `(u, β)` with the same
signs of the vertices of `P`. The integral of a polynomial is the sum of the integrals over the
simplices, and each of these is the absolute value of a determinant times a polynomial in the
vertices of the simplex.

* `TopComb.PolytopeSections.IsSectionTriangulation.setIntegral_eq_sum`: the integral over a section
  is the sum of the integrals over the simplices of a triangulation.
* `TopComb.PolytopeSections.isPreconnected_setOf_vertexSigns_eq`: the set of the pairs `(u, β)` with
  given vertex signs is convex and so connected.
* `TopComb.PolytopeSections.exists_sign_det_simplexMatrix`: the determinant of a simplex of the
  labelled triangulation has the same sign for all these pairs.
* `TopComb.PolytopeSections.isFractionOn_setIntegral`: if `u`, `β` and a translation `t` depend on
  parameters in such a way that the coordinates of the vertices of the sections are fractions, then
  the integral over the section is a fraction, with a bound for the degrees. Theorems 2.5, 2.12, 3.4
  and 3.10 of arXiv:2304.14239 are special cases, see
  `TopComb.PolytopeSections.SectionDegrees`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Sections 2 and 3.
-/

public section

open Set Convex MeasureTheory Measure Module TopComb.Polytopes
open scoped RealInnerProductSpace

namespace TopComb.PolytopeSections

/-! ### The sum over the simplices -/

section Sum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {P : Set E} {l : E →ₗ[ℝ] ℝ} {c : ℝ} {n : ℕ}
  {𝒯 : Finset (Fin (n + 1) → P.extremePoints ℝ × P.extremePoints ℝ)}

/-- A set whose affine hull has dimension less than `k` has `k`-dimensional measure zero. -/
theorem euclideanHausdorffMeasure_eq_zero_of_affineDim_lt {k : ℕ} {s : Set E}
    (h : affineDim s < k) : μHE[k] s = 0 := by
  refine euclideanHausdorffMeasure_eq_zero_of_subset (A := affineSpan ℝ s) ?_
    (subset_affineSpan ℝ s)
  rwa [direction_affineSpan, ← affineDim_def]

/-- **The integral over a section** is the sum of the integrals over the simplices of a
triangulation of the section. -/
theorem IsSectionTriangulation.setIntegral_eq_sum (h : IsSectionTriangulation P l c n 𝒯) {g : E → ℝ}
    (hg : IntegrableOn g {x ∈ P | l x = c} μHE[n]) :
    ∫ x in {x ∈ P | l x = c}, g x ∂μHE[n] =
      ∑ τ ∈ 𝒯, ∫ x in convexHull ℝ (range (sectionPoints l c τ)), g x ∂μHE[n] := by
  have h1 : {x ∈ P | l x = c} =
      ⋃ τ : 𝒯, convexHull ℝ (range (sectionPoints l c τ.1)) := by
    rw [← h.iUnion_eq, iUnion_subtype]
  rw [h1] at hg ⊢
  rw [integral_iUnion_ae (fun τ => ?_) (fun τ τ' hne => ?_) hg, tsum_fintype,
    Finset.sum_coe_sort 𝒯 fun τ => ∫ x in convexHull ℝ (range (sectionPoints l c τ)), g x ∂μHE[n]]
  · exact ((finite_range _).isCompact_convexHull (𝕜 := ℝ)).measurableSet.nullMeasurableSet
  · exact euclideanHausdorffMeasure_eq_zero_of_affineDim_lt
      (h.affineDim_inter_lt τ.2 τ'.2 fun h2 => hne (Subtype.ext h2))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integral over a translated set. -/
theorem setIntegral_image_add_right (S : Set E) (t : E) (g : E → ℝ) (n : ℕ) :
    ∫ x in (fun x => x + t) '' S, g x ∂μHE[n] = ∫ x in S, g (x + t) ∂μHE[n] :=
  ((IsometryEquiv.addRight t).measurePreserving_euclideanHausdorffMeasure n).setIntegral_image_emb
    (IsometryEquiv.addRight t).toHomeomorph.measurableEmbedding g S

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem image_add_right_convexHull_range {κ : Type*} (w : κ → E) (t : E) :
    (fun x => x + t) '' convexHull ℝ (range w) = convexHull ℝ (range fun i => w i + t) := by
  have h := (AffineMap.id ℝ E + AffineMap.const ℝ E t).image_convexHull (range w)
  rw [← range_comp] at h
  exact h

end Sum

/-! ### The pairs with given vertex signs -/

section Signs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Set E}
  {s : P.extremePoints ℝ → SignType}

/-- The set of the pairs `(u, β)` that give the vertices of `P` prescribed signs is convex. -/
theorem convex_setOf_vertexSigns_eq (s : P.extremePoints ℝ → SignType) :
    Convex ℝ {q : E × ℝ | vertexSigns P (innerₗ E q.1) q.2 = s} := by
  have h0 (σ : SignType) : Convex ℝ {x : ℝ | SignType.sign x = σ} := by
    cases σ
    · simp
    · have h : {x : ℝ | SignType.sign x = SignType.neg} = Iio 0 := ext fun _ => sign_eq_neg_one_iff
      exact h ▸ convex_Iio 0
    · have h : {x : ℝ | SignType.sign x = SignType.pos} = Ioi 0 := ext fun _ => sign_eq_one_iff
      exact h ▸ convex_Ioi 0
  have h1 : {q : E × ℝ | vertexSigns P (innerₗ E q.1) q.2 = s} =
      ⋂ v : P.extremePoints ℝ,
        ((innerₗ E (v : E)).comp (LinearMap.fst ℝ E ℝ) - LinearMap.snd ℝ E ℝ) ⁻¹'
          {x : ℝ | SignType.sign x = s v} := by
    ext q
    simp [funext_iff, vertexSigns_apply, real_inner_comm]
  rw [h1]
  exact convex_iInter fun v => (h0 (s v)).linear_preimage _

/-- The set of the pairs `(u, β)` that give the vertices of `P` prescribed signs is connected. -/
theorem isPreconnected_setOf_vertexSigns_eq (s : P.extremePoints ℝ → SignType) :
    IsPreconnected {q : E × ℝ | vertexSigns P (innerₗ E q.1) q.2 = s} :=
  (convex_setOf_vertexSigns_eq s).isPreconnected

/-- A pair of vertices of `P` that gives a vertex of the section for the signs `s`: a vertex of `P`
in the hyperplane, or the ends of an edge of `P` that crosses the hyperplane. -/
@[expose]
def IsSectionLabel (s : P.extremePoints ℝ → SignType) (q : P.extremePoints ℝ × P.extremePoints ℝ) :
    Prop :=
  q.1 = q.2 ∧ s q.1 = 0 ∨ (graph P).Adj q.1 q.2 ∧ s q.1 = 1 ∧ s q.2 = -1

/-- The point of a label depends continuously on the hyperplane. -/
theorem IsSectionLabel.continuousOn_sectionPoint {q : P.extremePoints ℝ × P.extremePoints ℝ}
    (hq : IsSectionLabel s q) : ContinuousOn (fun r : E × ℝ =>
      sectionPoint (innerₗ E r.1) r.2 (q.1 : E) q.2)
        {r | vertexSigns P (innerₗ E r.1) r.2 = s} := by
  rcases hq with ⟨h1, -⟩ | ⟨-, h1, h2⟩
  · simp only [h1, sectionPoint_self]
    exact continuousOn_const
  · have h3 (r : E × ℝ) (hr : r ∈ {r | vertexSigns P (innerₗ E r.1) r.2 = s}) :
        ⟪r.1, (q.2 : E)⟫ < ⟪r.1, (q.1 : E)⟫ := by
      have hr : vertexSigns P (innerₗ E r.1) r.2 = s := hr
      rw [← hr] at h1 h2
      exact (vertexSigns_eq_neg_one_iff.1 h2).trans (vertexSigns_eq_one_iff.1 h1)
    have h4 : ContinuousOn (fun r : E × ℝ => (⟪r.1, (q.1 : E)⟫ - ⟪r.1, (q.2 : E)⟫)⁻¹ •
        ((⟪r.1, (q.1 : E)⟫ - r.2) • (q.2 : E) + (r.2 - ⟪r.1, (q.2 : E)⟫) • (q.1 : E)))
        {r | vertexSigns P (innerₗ E r.1) r.2 = s} := by
      refine ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_) (by fun_prop)
      exact (sub_pos.2 (h3 r hr)).ne'
    exact h4.congr fun r hr => sectionPoint_eq (h3 r hr).ne'

end Signs

/-! ### The sign of the determinant -/

section Main

variable {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {s : P.extremePoints ℝ → SignType}
  {𝒯 : Finset (Fin (m + 1) → P.extremePoints ℝ × P.extremePoints ℝ)}
  {τ : Fin (m + 1) → P.extremePoints ℝ × P.extremePoints ℝ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- The sections of a polytope of dimension `m + 1` by hyperplanes have at most the dimension
`m`. -/
theorem affineDim_section_le (hP : IsPolytope P) (hd : affineDim P = m + 1) {u : E} (hu : u ≠ 0)
    (β : ℝ) : affineDim {x ∈ P | innerₗ E u x = β} ≤ m := by
  rcases {x ∈ P | innerₗ E u x = β}.eq_empty_or_nonempty with h | h
  · rw [h, affineDim_empty]
    exact Nat.zero_le m
  refine Nat.le_of_lt_succ ((affineDim_section_lt hP h ?_).trans_eq hd)
  by_contra! hcon
  have h1 : vectorSpan ℝ P = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← affineDim_def, hd, finrank_euclideanSpace_fin])
  have h2 : vectorSpan ℝ P ≤ LinearMap.ker (innerₗ E u) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change innerₗ E u (x - y) = 0
    rw [map_sub, hcon x hx, hcon y hy, sub_self]
  rw [h1] at h2
  have h3 : ⟪u, u⟫ = 0 := h2 (Submodule.mem_top (x := u))
  exact hu (inner_self_eq_zero.1 h3)

theorem simplexMatrix_add (w : Fin (m + 1) → E) (t u : E) :
    simplexMatrix (fun i => w i + t) u = simplexMatrix w u := by
  ext i j
  simp [simplexMatrix_apply]

/-- **The sign of the determinant of a simplex is constant**: let `P` have full dimension and
let `𝒯` be a triangulation of the sections by all hyperplanes with the vertex signs `s`. For `τ ∈ 𝒯`
the determinant with the rows `u` and `w i - w 0`, where the `w i` are the points of the labels
`τ i`, has the same sign for all these hyperplanes. -/
theorem exists_sign_det_simplexMatrix (hd : affineDim P = m + 1)
    (hs : ∀ i, IsSectionLabel s (τ i)) (hτ : τ ∈ 𝒯)
    (h : ∀ u β, vertexSigns P (innerₗ E u) β = s →
      IsSectionTriangulation P (innerₗ E u) β m 𝒯) :
    ∃ ε : ℝ, ∀ u β, vertexSigns P (innerₗ E u) β = s →
      |(simplexMatrix (sectionPoints (innerₗ E u) β τ) u).det| =
        ε * (simplexMatrix (sectionPoints (innerₗ E u) β τ) u).det := by
  let U : Set (E × ℝ) := {q | vertexSigns P (innerₗ E q.1) q.2 = s}
  let g (q : E × ℝ) : ℝ := (simplexMatrix (sectionPoints (innerₗ E q.1) q.2 τ) q.1).det
  have hin (q : E × ℝ) (hq : q ∈ U) (i) : ⟪q.1, sectionPoints (innerₗ E q.1) q.2 τ i⟫ = q.2 :=
    ((h q.1 q.2 hq).mem_section hτ i).2
  have hu (q : E × ℝ) (hq : q ∈ U) : q.1 ≠ 0 := by
    intro h0
    have h1 := h q.1 q.2 hq
    have h2 := hin q hq 0
    rw [h0, inner_zero_left] at h2
    have h3 : {x ∈ P | innerₗ E q.1 x = q.2} = P := by
      rw [h0, ← h2]
      simp
    have h4 := h1.affineDim_eq
    rw [h3, hd] at h4
    omega
  have hne (q : E × ℝ) (hq : q ∈ U) : g q ≠ 0 :=
    det_simplexMatrix_ne_zero (hu q hq) (hin q hq) ((h q.1 q.2 hq).affineIndependent τ hτ)
  have hcont : ContinuousOn g U := by
    have h1 (i : Fin (m + 1)) : ContinuousOn
        (fun q : E × ℝ => sectionPoints (innerₗ E q.1) q.2 τ i) U :=
      (hs i).continuousOn_sectionPoint
    have h2 (i j : Fin (m + 1)) : ContinuousOn
        (fun q : E × ℝ => (sectionPoints (innerₗ E q.1) q.2 τ i) j) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn (h1 i)
    simp only [g, Matrix.det_apply', simplexMatrix_apply]
    refine continuousOn_finsetSum _ fun π _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => ?_)
    split_ifs
    · fun_prop
    · exact (h2 _ _).sub (h2 _ _)
  by_cases hU : U.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hU
    refine ⟨SignType.sign (g q₀), fun u β hs => ?_⟩
    rw [(isPreconnected_setOf_vertexSigns_eq s).sign_eq_of_continuousOn hcont hne hq₀
      (show (u, β) ∈ U from hs)]
    exact (sign_mul_self _).symm
  · exact ⟨0, fun u β hs => absurd ⟨(u, β), hs⟩ hU⟩

/-- **The integral over the sections with fixed vertex signs.** Let `P` be a polytope of dimension
`d = m + 1`, let `f` be a polynomial and `s` a vector of vertex signs. Let the unit vector `u`, the
number `β` and the vector `t` be functions of a point `y` of a set `U`, and let `s` be the vertex
signs for the hyperplane `{x | ⟪u y, x⟫ = β y}` for all `y ∈ U`. Assume that

* the coordinates of `u` are polynomials in `y` of degree at most `e'`,
* for each label `q` the coordinates of the point of `q` in the hyperplane, translated by `t`, are
  fractions with the denominator `∏ i, (L i)^(δ q i)`, and the degree of the numerator exceeds the
  degree of the denominator by at most `e`.

Then the integral of `x ↦ f (x + t y)` over the section by the hyperplane is a fraction with the
denominator `∏ i, (L i)^(N i)`, where `N` bounds the sum
`(deg f + d - 1) δ (τ 0) + (deg f + 1) ∑_{i ≠ 0} δ (τ i)` for the possible simplices, and the degree
of the numerator exceeds the degree of the denominator by at most `e' + (d - 1 + deg f) e`.

The proof writes the integral as the sum over one labelled triangulation of
`± det (simplexMatrix w u)` times the polynomial `simplexPoly` in the vertices `w`. -/
theorem isFractionOn_setIntegral (hP : IsPolytope P) (hd : affineDim P = m + 1)
    (f : MvPolynomial (Fin (m + 1)) ℝ) {σ K : Type*} [Fintype K] {U : Set (σ → ℝ)}
    {L : K → MvPolynomial σ ℝ} (hL : ∀ i, (L i).totalDegree ≤ 1) {u t : (σ → ℝ) → E}
    {β : (σ → ℝ) → ℝ} (hU : ∀ y ∈ U, vertexSigns P (innerₗ E (u y)) (β y) = s)
    (hu1 : ∀ y ∈ U, ‖u y‖ = 1) {δ : P.extremePoints ℝ × P.extremePoints ℝ → K → ℕ} {e e' : ℕ}
    (hu : ∀ j, IsFractionOn U L 0 e' fun y => u y j)
    (hw : ∀ q, IsSectionLabel s q → ∀ j, IsFractionOn U L (δ q) e fun y =>
      (sectionPoint (innerₗ E (u y)) (β y) (q.1 : E) q.2 + t y) j) {N : K → ℕ}
    (hN : ∀ τ : Fin (m + 1) → P.extremePoints ℝ × P.extremePoints ℝ, Function.Injective τ →
      (∀ i, IsSectionLabel s (τ i)) →
        (f.totalDegree + m) • δ (τ 0) + (f.totalDegree + 1) • ∑ i : Fin m, δ (τ i.succ) ≤ N) :
    IsFractionOn U L N (e' + (m + f.totalDegree) * e) fun y =>
      ∫ x in P ∩ {x | ⟪u y, x⟫ = β y}, MvPolynomial.eval (x + t y).ofLp f ∂μHE[m] := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, by simp, fun y hy => absurd hy (notMem_empty y)⟩
  have hsame (y) (hy : y ∈ U) : SameVertexSigns P (innerₗ E (u y₀)) (β y₀) (innerₗ E (u y)) (β y) :=
    Or.inl ((hU y hy).trans (hU y₀ hy₀).symm)
  have hdim : affineDim {x ∈ P | innerₗ E (u y₀) x = β y₀} ≤ m :=
    affineDim_section_le hP hd (fun h0 => by simpa [h0] using hu1 y₀ hy₀) _
  rcases hdim.lt_or_eq with hlt | heq
  · refine (((IsFractionOn.const 0).mono hL zero_le (Nat.zero_le _))).congr fun y hy => ?_
    refine setIntegral_measure_zero _ (euclideanHausdorffMeasure_eq_zero_of_affineDim_lt ?_)
    exact ((hsame y hy).affineDim_section_eq hP).trans_lt hlt
  have h𝒯 := exists_isSectionTriangulation hP (innerₗ E (u y₀)) (β y₀)
  rw [heq, hU y₀ hy₀] at h𝒯
  obtain ⟨𝒯, h1, h2⟩ := h𝒯
  have h2 (u' β') (h : vertexSigns P (innerₗ E u') β' = s) :
      IsSectionTriangulation P (innerₗ E u') β' m 𝒯 := h2 _ _ (Or.inl (h.trans (hU y₀ hy₀).symm))
  have hsign (τ) (hτ : τ ∈ 𝒯) := exists_sign_det_simplexMatrix hd (h1 τ hτ) hτ h2
  choose! ε hε using hsign
  -- the vertices of the translated simplices
  let W (τ : Fin (m + 1) → P.extremePoints ℝ × P.extremePoints ℝ) (y : σ → ℝ) (i : Fin (m + 1)) :
    E := sectionPoints (innerₗ E (u y)) (β y) τ i + t y
  refine (IsFractionOn.sum (s := 𝒯) (g := fun τ y => ε τ * ((simplexMatrix (W τ y) (u y)).det *
    MvPolynomial.eval (fun q => W τ y q.1 q.2) (simplexPoly (Fin (m + 1)) f)))
      fun τ hτ => ?_).congr fun y hy => ?_
  · have hinj : Function.Injective τ := fun i j hij =>
      ((h2 _ _ (hU y₀ hy₀)).affineIndependent τ hτ).injective (by simp only [sectionPoints, hij])
    have hW (i j) : IsFractionOn U L (δ (τ i)) e fun y => W τ y i j := hw _ (h1 τ hτ i) j
    have hM (i j) : IsFractionOn U L
        ((Fin.cons 0 fun i => δ (τ i.succ) + δ (τ 0) : Fin (m + 1) → K → ℕ) i)
        ((Fin.cons e' fun _ => e : Fin (m + 1) → ℕ) i)
        fun y => simplexMatrix (W τ y) (u y) i j := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [simplexMatrix_apply] using hu j
      · simp only [simplexMatrix_apply, Fin.cons_succ, Fin.succ_ne_zero, ite_false]
        exact ((hW i.succ j).mono hL (le_add_of_nonneg_right zero_le) le_rfl).sub
          ((hW 0 j).mono hL (le_add_of_nonneg_left zero_le) le_rfl)
    refine (((IsFractionOn.det hM).mul (IsFractionOn.eval_polynomial hL hW
      (totalDegree_simplexPoly_le f))).const_mul (ε τ)).mono hL
        (le_trans (le_of_eq ?_) (hN τ hinj (h1 τ hτ))) (le_of_eq ?_)
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
  · have h3 := h2 _ _ (hU y hy)
    have h4 : Continuous fun x : E => MvPolynomial.eval (x + t y).ofLp f := by
      have h5 := (MvPolynomial.continuous_eval f).comp (PiLp.continuous_ofLp 2 fun _ => ℝ)
      exact h5.comp (continuous_id.add continuous_const)
    have hc : IsClosed {x : E | ⟪u y, x⟫ = β y} := isClosed_eq (by fun_prop) continuous_const
    have h5 := integrableOn_of_isCompact_of_subset_hyperplane (hu1 y hy)
      (hP.isCompact.inter_right hc) inter_subset_right h4.continuousOn
    rw [finrank_euclideanSpace_fin] at h5
    refine (h3.setIntegral_eq_sum h5).trans (Finset.sum_congr rfl fun τ hτ => ?_)
    have h6 (i) : ⟪u y, W τ y i⟫ = β y + ⟪u y, t y⟫ := by
      rw [inner_add_right]
      exact congrArg (· + _) (h3.mem_section hτ i).2
    have h7 := setIntegral_convexHull_eq_abs_det (hu1 y hy) h6 f
    have h8 : simplexMatrix (W τ y) (u y) =
        simplexMatrix (sectionPoints (innerₗ E (u y)) (β y) τ) (u y) := simplexMatrix_add _ _ _
    rw [Nat.add_sub_cancel, h8, hε τ hτ _ _ (hU y hy), ← h8, mul_assoc] at h7
    rw [← h7, ← setIntegral_image_add_right _ (t y) fun x : E => MvPolynomial.eval x.ofLp f,
      image_add_right_convexHull_range]

end Main

end TopComb.PolytopeSections
