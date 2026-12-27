module

public import LecturesOnDiscreteGeometry.Chapter14.Medians
public import TopComb.AlmostSphericalSections.FewFacets
public import TopComb.Polytopes.FaceDictionary
public import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
import TopComb.Convex.HannerPolytopes

/-!
# Chapter 14: Many faces of symmetric polytopes

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.5, pp. 347–348.

The vertices of a polytope `P` are the members of `P.extremePoints ℝ`, and its facets are the sets
`H` with `Convex.IsFacet P H`. The norm of a symmetric convex body `K` is `gauge K`, and the dual
set `K*` is `InnerProductSpace.oneSidedPolar K`.
-/

public section

open Convex MeasureTheory Metric Module Set TauCeti.Probability TopComb TopComb.Polytopes

open scoped Pointwise

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **Theorem 14.5.1** (p. 347). For an `n`-dimensional convex polytope `P` in `ℝ^n` that is
symmetric about the origin, the product of the logarithms of the number of vertices and of the
number of facets is at least `n / 16`. -/
theorem theorem_14_5_1 {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsPolytope P)
    (hsymm : ∀ x ∈ P, -x ∈ P) (hi : (interior P).Nonempty) :
    (n : ℝ) / 16 ≤
      Real.log (P.extremePoints ℝ).ncard * Real.log {H | IsFacet P H}.ncard := by
  have h := finrank_le_log_vertices_mul_log_facets hP ⟨hP.convex, hP.isCompact, hsymm, hi⟩
  rw [finrank_euclideanSpace_fin, polytopeFacets_eq hP] at h
  linarith

/-- **Exercise 14.5.1** (p. 348). There are constants `c, C > 0` such that for every `n ≥ 1` there
is an `n`-dimensional convex polytope in `ℝ^n`, symmetric about the origin, for which the logarithm
of the number of vertices and the logarithm of the number of facets are between `c √n` and `C √n`.
-/
theorem exercise_14_5_1 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsPolytope P ∧ (∀ x ∈ P, -x ∈ P) ∧
      (interior P).Nonempty ∧
      Real.log (P.extremePoints ℝ).ncard ∈ Icc (c * √n) (C * √n) ∧
      Real.log {H | IsFacet P H}.ncard ∈ Icc (c * √n) (C * √n) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    exists_polytope_log_card_vertices_facets (a := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨c, C, hc, hC, fun n hn ↦ ?_⟩
  obtain ⟨V, h1, h2, -, h3, h4, h5, h6⟩ := h n hn
  have hP : IsPolytope (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) := ⟨V, rfl⟩
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, polytopeFacets_eq hP] at h5 h6
  rw [Real.sqrt_eq_rpow]
  refine ⟨_, hP, fun x hx ↦ ?_, ⟨0, mem_interior_iff_mem_nhds.2
    (Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos) h2)⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
  have hV : -(V : Set (EuclideanSpace ℝ (Fin n))) = V := by
    ext y
    exact ⟨fun hy ↦ by simpa using h1 _ hy, fun hy ↦ h1 y hy⟩
  rw [← hV, convexHull_neg]
  simpa using hx

/-- **Exercise 14.5.2(a)** (p. 348). Let `K` be a convex compact set in `ℝ^n` that is symmetric
about the origin and has interior points. Then `‖x‖_K ‖x‖_{K*} ≥ 1` for all unit vectors `x`. -/
theorem exercise_14_5_2_a {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKc : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K) (hi : (interior K).Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    1 ≤ gauge K x * gauge (InnerProductSpace.oneSidedPolar K) x := by
  have h := (IsSymmetricBody.mk hK hKc hsymm hi).abs_inner_le x x
  rwa [real_inner_self_eq_norm_sq, hx, one_pow, abs_one] at h

/-- The median of a positive measurable function: it is positive, and larger numbers `t` satisfy
`P[f ≤ t] > 1/2`. -/
private theorem med_pos_and {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (h : ∀ x, 0 < f x) :
    0 < med P f ∧ ∀ t, med P f < t → 1 / 2 < P.real {x | f x ≤ t} := by
  have h0 : 0 < med P f := by
    by_contra! h1
    have h2 : {x | med P f < f x} = univ := eq_univ_of_forall fun x ↦ h1.trans_lt (h x)
    have h3 := (lemma_14_3_1 P hf).2
    rw [h2, probReal_univ] at h3
    norm_num at h3
  refine ⟨h0, fun t ht ↦ ?_⟩
  by_contra! h1
  have h2 : BddAbove {t | P.real {ω | f ω ≤ t} ≤ 1 / 2} := by
    by_contra h2
    exact h0.ne' (Real.sSup_of_not_bddAbove h2)
  exact (le_csSup h2 h1).not_gt ht

/-- The product of the medians of two positive functions with `f g ≥ 1` is at least `1`. -/
private theorem one_le_med_mul_med {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, 1 ≤ f x * g x) : 1 ≤ med P f * med P g := by
  have hf0 (x) : 0 < f x := (h0 x).lt_of_ne fun h1 ↦ by
    have h2 := h x
    rw [← h1, zero_mul] at h2
    exact h2.not_gt one_pos
  have hg0 (x) : 0 < g x := pos_of_mul_pos_right (one_pos.trans_le (h x)) (h0 x)
  obtain ⟨h1, h2⟩ := med_pos_and P hf hf0
  obtain ⟨h3, h4⟩ := med_pos_and P hg hg0
  by_contra! h5
  obtain ⟨b, hb1, hb2⟩ := exists_between ((lt_div_iff₀' h1).2 h5)
  have hb0 := h3.trans hb1
  obtain ⟨a, ha1, ha2⟩ := exists_between ((lt_div_iff₀ hb0).2 ((lt_div_iff₀' h1).1 hb2))
  have h6 : Disjoint {x | f x ≤ a} {x | g x ≤ b} := by
    rw [disjoint_left]
    intro x hx hx'
    have h7 : f x * g x ≤ a * b := mul_le_mul hx hx' (hg0 x).le (h1.trans ha1).le
    exact ((h x).trans h7).not_gt ((lt_div_iff₀ hb0).1 ha2)
  have h7 := measureReal_union (μ := P) h6 (measurableSet_le hg measurable_const)
  have h8 : P.real ({x | f x ≤ a} ∪ {x | g x ≤ b}) ≤ 1 := measureReal_le_one
  linarith [h2 a ha1, h4 b hb1]

/-- **Exercise 14.5.2(b)** (p. 348), for nonnegative functions. If `f` and `g` are measurable
functions on the sphere `S^(n-1)`, `n ≥ 1`, with `f ≥ 0` and `f(x) g(x) ≥ 1` for all `x`, then
`med(f) med(g) ≥ 1`. -/
theorem exercise_14_5_2_b (hn : 1 ≤ n) {f g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, 1 ≤ f x * g x) :
    1 ≤ med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f *
      med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) g := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact one_le_med_mul_med _ hf hg h0 h

/-- A function with two values, each on a set of probability `1/2`: the median is the larger one. -/
private theorem med_two_values {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} [DecidablePred (· ∈ A)] (hA : P.real Aᶜ = 1 / 2) {u v : ℝ}
    (huv : u ≤ v) : med P (fun x ↦ if x ∈ A then v else u) = v := by
  have h : {t | P.real {x | (if x ∈ A then v else u) ≤ t} ≤ 1 / 2} = Iio v := by
    ext t
    simp only [mem_ofPred_eq, mem_Iio]
    constructor
    · intro h
      by_contra! h1
      have h2 : {x | (if x ∈ A then v else u) ≤ t} = univ := eq_univ_of_forall fun x ↦ by
        change (if x ∈ A then v else u) ≤ t
        split_ifs
        exacts [h1, huv.trans h1]
      rw [h2, probReal_univ] at h
      norm_num at h
    · intro h
      rw [← hA]
      refine measureReal_mono fun x hx hxA ↦ ?_
      change (if x ∈ A then v else u) ≤ t at hx
      rw [ite_eq_left hxA] at hx
      exact h.not_ge hx
  rw [med, h, csSup_Iio]

/-- **Exercise 14.5.2(b), negative functions** (p. 348). The sign condition in `exercise_14_5_2_b`
is needed: on the sphere `S⁰`, which consists of two points, there are functions `f, g < 0` with
`f(x) g(x) = 1` for all `x` and `med(f) med(g) = 1/2`. -/
theorem exercise_14_5_2_b_negative :
    ∃ f g : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℝ, Measurable f ∧ Measurable g ∧
      (∀ x, f x < 0 ∧ g x < 0 ∧ f x * g x = 1) ∧
      med (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) f *
        med (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) g = 1 / 2 := by
  classical
  let a : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).real {a} = 1 / 2 := by
    rw [measureReal_def, uniformSphereMeasure_singleton_of_finrank_eq_one (by simp) a]
    simp
  have h2 : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).real {a}ᶜ = 1 / 2 := by
    rw [measureReal_compl (measurableSet_singleton a), probReal_univ, h1]
    norm_num
  refine ⟨fun x ↦ if x ∈ ({a} : Set _) then -1 else -2,
    fun x ↦ if x ∈ ({a}ᶜ : Set _) then -1 / 2 else -1,
    Measurable.ite (measurableSet_singleton a) measurable_const measurable_const,
    Measurable.ite (measurableSet_singleton a).compl measurable_const measurable_const,
    fun x ↦ ?_, ?_⟩
  · by_cases hx : x = a
    · simp [hx]
    · simp only [mem_singleton_iff, mem_compl_iff, hx, not_false_eq_true, ite_true, ite_false]
      norm_num
  · rw [med_two_values _ h2 (by norm_num), med_two_values _ (by rw [compl_compl, h1]) (by norm_num)]
    norm_num

/-- **Lemma 14.5.2** (p. 348). Let `P` be an `n`-dimensional convex polytope in `ℝ^n`, `n ≥ 1`, that
is symmetric about the origin, let `P*` be the dual polytope, and let `f_P` and `f_{P*}` be the
restrictions of the norms of `P` and of `P*` to the sphere `S^(n-1)`. Then `med(f_P) med(f_{P*}) ≥
1`. -/
theorem lemma_14_5_2 (hn : 1 ≤ n) {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsPolytope P)
    (hsymm : ∀ x ∈ P, -x ∈ P) (hi : (interior P).Nonempty) :
    1 ≤ med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) (fun x ↦ gauge P x) *
      med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ gauge (InnerProductSpace.oneSidedPolar P) x) := by
  have hK := IsSymmetricBody.mk hP.convex hP.isCompact hsymm hi
  exact exercise_14_5_2_b hn (hK.continuous_gauge.comp continuous_subtype_val).measurable
    (hK.oneSidedPolar.continuous_gauge.comp continuous_subtype_val).measurable
    (fun x ↦ gauge_nonneg _) fun x ↦ exercise_14_5_2_a hP.convex hP.isCompact hsymm hi
      (mem_sphere_zero_iff_norm.1 x.2)

end LecturesOnDiscreteGeometry
