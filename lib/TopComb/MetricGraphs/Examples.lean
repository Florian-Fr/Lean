module

public import Mathlib.Analysis.Complex.Basic
public import TopComb.MetricGraphs.ShortestPaths
public import TopComb.MetricGraphs.Topology
import Mathlib.Analysis.Convex.Topology

/-!
# Examples of metric graphs

`parallelGraph ι` is the graph with two vertices and one edge between them for each `i : ι`. The
distance of the vertices in the metric graph is the infimum of the lengths
(`vertexEDist_parallelGraph`).

* `vertex_parallelGraph_eq`: if the infimum of the lengths is `0`, then the two vertices are the
  same point of the metric graph, although no edge has length `0`.
* `exists_not_exists_shortest_path`: a complete length space with finite distances and two points
  that are not joined by a shortest path. The lengths of the edges are `1 + 1 / (n + 1)`.
* `exists_curves_forall_isEmpty_isometryEquiv`: a compact convex subset of the plane that is covered
  by a family of simple curves of finite length with common ends and disjoint interiors. It is not a
  metric graph, because every point of an edge has a neighbourhood that is isometric to an interval
  (`MetricGraph.exists_isOpen_add_eq`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercises 2.5.24,
  3.2.10, 3.2.11 and 3.2.16.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti Metric TopComb.LengthStructures
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGraphs

/-! ### Two vertices and many edges -/

variable {ι : Type*} {ℓ : ι → ℝ≥0}

variable (ι) in
/-- The graph with the two vertices `false`, `true` and an edge from `false` to `true` for each
`i : ι`. -/
def parallelGraph : Multigraph Bool ι where
  ends _ b := b

theorem isConnected_parallelGraph [Nonempty ι] : IsConnected (parallelGraph ι) where
  nonempty := inferInstance
  exists_isWalk u v := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    by_cases h : u = v
    · exact ⟨[], h⟩
    · exact ⟨[(i, u)], rfl, (Bool.eq_not_of_ne (Ne.symm h)).symm⟩

/-- The distance of the two vertices is the infimum of the lengths of the edges. -/
theorem vertexEDist_parallelGraph :
    vertexEDist (parallelGraph ι) ℓ false true = ⨅ i, (ℓ i : ℝ≥0∞) := by
  refine le_antisymm (le_iInf fun i => vertexEDist_ends_le (Γ := parallelGraph ι) i false)
    (le_vertexEDist_iff.2 fun L hL => ?_)
  rcases L with _ | ⟨q, L⟩
  · exact absurd (show false = true from hL) Bool.false_ne_true
  · refine (iInf_le _ q.1).trans ?_
    rw [walkLength_cons, ENNReal.coe_add]
    exact le_self_add

/-- **Different vertices of a graph can be the same point of the metric graph** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.2.11), for infinitely many
edges whose lengths have the infimum `0`. -/
theorem vertex_parallelGraph_eq (h : ⨅ i, (ℓ i : ℝ≥0∞) = 0) :
    MetricGraph.vertex (parallelGraph ι) ℓ false = MetricGraph.vertex (parallelGraph ι) ℓ true := by
  rw [MetricGraph.vertex_eq_vertex_iff, vertexEDist_parallelGraph, h]

private theorem tendsto_length (a : ℝ≥0) :
    Tendsto (fun n : ℕ => ((a + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 a) := by
  rw [ENNReal.tendsto_coe]
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

/-- The infimum of the lengths `a + 1 / (n + 1)` is `a`. -/
theorem iInf_length (a : ℝ≥0) : ⨅ n : ℕ, ((a + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) = a :=
  le_antisymm (ge_of_tendsto' (tendsto_length a) fun n => iInf_le _ n)
    (le_iInf fun _ => ENNReal.coe_le_coe.2 le_self_add)

/-- **The infimum over the walks need not be attained** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Exercise 3.2.10): in the graph with two vertices and edges of length
`1 + 1 / (n + 1)`, no walk between the vertices is as short as their distance. -/
theorem not_exists_isWalk_walkLength_eq : ¬ ∃ L, IsWalk (parallelGraph ℕ) false L true ∧
    (walkLength (fun n : ℕ => 1 + 1 / ((n : ℝ≥0) + 1)) L : ℝ≥0∞) =
      vertexEDist (parallelGraph ℕ) (fun n : ℕ => 1 + 1 / ((n : ℝ≥0) + 1)) false true := by
  rintro ⟨L, hL, h⟩
  rw [vertexEDist_parallelGraph, iInf_length, ENNReal.coe_inj] at h
  rcases L with _ | ⟨q, L⟩
  · exact Bool.false_ne_true hL
  · rw [walkLength_cons, add_assoc] at h
    have h1 : (0 : ℝ≥0) < 1 / ((q.1 : ℝ≥0) + 1) := by positivity
    exact (lt_add_of_pos_right 1 (h1.trans_le le_self_add)).ne' h

/-- **A graph without a shortest path between its two vertices**: this holds if the infimum of the
lengths of the edges is positive and is not attained. -/
theorem not_exists_shortest_path_parallelGraph {a : ℝ≥0} (ha : 0 < a)
    (h : ⨅ i, (ℓ i : ℝ≥0∞) = a) (hℓ : ∀ i, a < ℓ i) :
    ¬ ∃ γ : ℝ → MetricGraph (parallelGraph ι) ℓ, IsCurveJoining γ (.vertex _ ℓ false)
      (.vertex _ ℓ true) ∧ eVariationOn γ (Icc 0 1) =
        edist (MetricGraph.vertex (parallelGraph ι) ℓ false) (.vertex _ ℓ true) := by
  rintro ⟨γ, hγ, hlen⟩
  have hd : edist (MetricGraph.vertex (parallelGraph ι) ℓ false) (.vertex _ ℓ true) = a := by
    rw [MetricGraph.edist_vertex_vertex, vertexEDist_parallelGraph, h]
  have ha' : (0 : ℝ) < a := ha
  -- The curve does not contain a point of the interior of an edge.
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v, γ t = .vertex _ ℓ v := by
    intro t ht
    rcases MetricGraph.eq_vertex_or_eq_point (γ t) with ⟨v, hv⟩ | ⟨i, s, hs, hi⟩
    · exact ⟨v, hv⟩
    have hi' : (a : ℝ) < ℓ i := hℓ i
    have h1 := edist_add_edist_le_eVariationOn (γ := γ) ht
    rw [hlen, hγ.source, hγ.target, hd, hi, edist_comm,
      MetricGraph.edist_point_vertex i (Ioo_subset_Icc_self hs),
      MetricGraph.edist_point_vertex i (Ioo_subset_Icc_self hs)] at h1
    change min (_ + vertexEDist (parallelGraph ι) ℓ false false)
      (_ + vertexEDist (parallelGraph ι) ℓ true false) +
      min (_ + vertexEDist (parallelGraph ι) ℓ false true)
      (_ + vertexEDist (parallelGraph ι) ℓ true true) ≤ _ at h1
    rw [vertexEDist_comm (Γ := parallelGraph ι) true false, vertexEDist_parallelGraph, h,
      vertexEDist_self, vertexEDist_self, add_zero, add_zero, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (sub_nonneg.2 hs.2.le) ha'.le, ← ENNReal.ofReal_add hs.1.le ha'.le,
      ← ENNReal.ofReal_min, ← ENNReal.ofReal_min, ← ENNReal.ofReal_add
        (le_min hs.1.le (by linarith [hs.2])) (le_min (by linarith [hs.1]) (by linarith [hs.2])),
      ENNReal.ofReal_le_ofReal_iff ha'.le] at h1
    have hs1 := hs.1
    have hs2 := hs.2
    rcases min_choice s (ℓ i - s + a) with h2 | h2 <;>
    rcases min_choice (s + a) (ℓ i - s) with h3 | h3 <;>
    rw [h2, h3] at h1 <;> linarith
  -- So the distance from the first vertex takes only two values on the curve.
  have hc : ContinuousOn (fun t => edist (MetricGraph.vertex _ ℓ false) (γ t)) (Icc 0 1) :=
    (continuous_const.edist continuous_id).comp_continuousOn hγ.continuousOn
  have h1 := (isPreconnected_Icc.image _ hc).ordConnected.out
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    (show ((a / 2 : ℝ≥0) : ℝ≥0∞) ∈ _ by
      simp only [hγ.source, hγ.target, hd, edist_self]
      exact ⟨zero_le, ENNReal.coe_le_coe.2 (half_le_self zero_le)⟩)
  obtain ⟨t, ht, h2⟩ := h1
  obtain ⟨v, hv⟩ := key t ht
  have ha2 : (0 : ℝ≥0) < a / 2 := half_pos ha
  simp only [hv] at h2
  cases v
  · rw [edist_self] at h2
    exact (ENNReal.coe_pos.2 ha2).ne h2
  · rw [hd, ENNReal.coe_inj] at h2
    exact (half_lt_self ha).ne' h2

/-- **A complete length space without a shortest path between two of its points** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 2.5.24). The distance is
finite. -/
theorem exists_not_exists_shortest_path : ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧
    IsLengthSpace X ∧ ∃ x y : X, ¬ ∃ γ : ℝ → X, IsCurveJoining γ x y ∧
      eVariationOn γ (Icc 0 1) = edist x y := by
  refine ⟨MetricGraph (parallelGraph ℕ) fun n : ℕ => 1 + 1 / ((n : ℝ≥0) + 1),
    MetricGraph.metricSpace _ _ isConnected_parallelGraph, ?_, ?_, .vertex _ _ false,
    .vertex _ _ true, ?_⟩
  · exact MetricGraph.completeSpace one_pos fun n => le_self_add
  · exact MetricGraph.instIsLengthSpace
  · exact not_exists_shortest_path_parallelGraph one_pos (iInf_length 1) fun n =>
      lt_add_of_pos_right 1 (by positivity)

/-! ### A length space covered by curves that is not a metric graph -/

/-- **A metric graph is one-dimensional**: if a metric graph with finite distances has at least two
points, then there is a nonempty open set in which one of any three points lies between the two
others. -/
theorem MetricGraph.exists_isOpen_add_eq {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}
    (hfin : ∀ x y : MetricGraph Γ ℓ, edist x y ≠ ∞) [Nontrivial (MetricGraph Γ ℓ)] :
    ∃ U : Set (MetricGraph Γ ℓ), IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
      edist x z = edist x y + edist y z ∨ edist x y = edist x z + edist z y ∨
        edist y z = edist y x + edist x z := by
  obtain ⟨e, he⟩ : ∃ e, 0 < ℓ e := by
    by_contra! h
    have h0 (e : E) : ℓ e = 0 := nonpos_iff_eq_zero.1 (h e)
    have hx (x : MetricGraph Γ ℓ) : ∃ v, x = vertex Γ ℓ v := by
      rcases eq_vertex_or_eq_point x with hv | ⟨e, s, hs, -⟩
      · exact hv
      · rw [h0] at hs
        exact absurd (hs.1.trans hs.2) (lt_irrefl _)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (MetricGraph Γ ℓ)
    obtain ⟨u, rfl⟩ := hx x
    obtain ⟨v, rfl⟩ := hx y
    obtain ⟨L, hL⟩ := vertexEDist_ne_top_iff.1 (edist_vertex_vertex (ℓ := ℓ) u v ▸ hfin _ _)
    have h1 : walkLength ℓ L = 0 := by simp [walkLength, h0]
    have h2 := hL.vertexEDist_le (ℓ := ℓ)
    rw [h1, ENNReal.coe_zero, nonpos_iff_eq_zero] at h2
    exact hxy (vertex_eq_vertex_iff.2 h2)
  have he' : (0 : ℝ) < ℓ e := he
  refine ⟨point Γ ℓ e '' Ioo (ℓ e / 4) (3 * ℓ e / 4),
    isOpen_image_point_Ioo e (by linarith) (by linarith),
    ⟨_, ℓ e / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  have hd {s t : ℝ} (hs : s ∈ Ioo (ℓ e / 4 : ℝ) (3 * ℓ e / 4))
      (ht : t ∈ Ioo (ℓ e / 4 : ℝ) (3 * ℓ e / 4)) :
      edist (point Γ ℓ e s) (point Γ ℓ e t) = ENNReal.ofReal |s - t| := by
    refine edist_point_point_of_le e ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    have : |s - t| ≤ ℓ e / 2 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    linarith
  have hab {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
      ENNReal.ofReal |a - c| = ENNReal.ofReal |a - b| + ENNReal.ofReal |b - c| := by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_sub_comm a c, abs_sub_comm a b,
      abs_sub_comm b c, abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg (sub_nonneg.2 hbc),
      abs_of_nonneg (sub_nonneg.2 (hab.trans hbc))]
    congr 1
    ring
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  rw [hd hx hy, hd hy hz, hd hx hz, hd hz hy, hd hy hx]
  have hc (a b : ℝ) : ENNReal.ofReal |a - b| = ENNReal.ofReal |b - a| := by rw [abs_sub_comm]
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  · exact .inl (hab h1 h2)
  · exact .inl (hab h1 h2)
  · exact .inr (.inl (hab h3 h2))
  · exact .inr (.inr (by rw [hc y z, hc y x, hc x z, add_comm]; exact hab h3 h1))
  · exact .inr (.inr (hab h1 h3))
  · exact .inr (.inl (by rw [hc x y, hc x z, hc z y, add_comm]; exact hab h2 h3))
  · exact .inl (by rw [hc x z, hc x y, hc y z, add_comm]; exact hab h2 h1)
  · exact .inl (by rw [hc x z, hc x y, hc y z, add_comm]; exact hab h2 h1)

/-- The region between the segment `[0, 1]` and the parabola `y = x (1 - x)`. -/
private def lens : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ z.re * (1 - z.re)}

private theorem mem_lens {z : ℂ} : z ∈ lens ↔ 0 ≤ z.im ∧ z.im ≤ z.re * (1 - z.re) := .rfl

private theorem convex_lens : Convex ℝ lens := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  simp only [mem_lens, Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re,
    smul_eq_mul]
  refine ⟨by positivity, ?_⟩
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.re - y.re)),
    mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]

/-- Every nonempty open subset of the region contains the vertices of a triangle that is not
degenerate. -/
private theorem exists_triangle {U : Set lens} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ h : ℝ, 0 < h ∧ ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, dist x y = h ∧ dist y z = √2 * h ∧
      dist x z = h := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  have h0 : ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < z.re * (1 - z.re)}).Nonempty :=
    ⟨⟨1 / 2, 1 / 8⟩, by norm_num, by norm_num⟩
  have h1 : IsOpen ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < z.re * (1 - z.re)}) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im
      (Complex.continuous_re.mul (continuous_const.sub Complex.continuous_re)))
  have hsub : ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < z.re * (1 - z.re)}) ⊆ lens :=
    fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have h2 : (interior lens).Nonempty := h0.mono (interior_maximal hsub h1)
  obtain ⟨x, hx⟩ := hne
  have h3 : (x : ℂ) ∈ closure (interior lens) := by
    rw [convex_lens.closure_interior_eq_closure_of_nonempty_interior h2]
    exact subset_closure x.2
  obtain ⟨p, hpO, hp⟩ := mem_closure_iff.1 h3 O hO hx
  obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_interior) p ⟨hpO, hp⟩
  have hh : (0 : ℝ) < ε / 2 := half_pos hε
  have hmem {w : ℂ} (hw : ‖w‖ = ε / 2) : p + w ∈ O ∩ interior lens :=
    hε' (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hw]; exact half_lt_self hε)
  have hw1 : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hw2 : ‖((ε / 2 : ℝ) : ℂ) * Complex.I‖ = ε / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, hw1]
  refine ⟨ε / 2, hh, ⟨p, interior_subset hp⟩, hpO, ⟨_, interior_subset (hmem hw1).2⟩,
    (hmem hw1).1, ⟨_, interior_subset (hmem hw2).2⟩, (hmem hw2).1, ?_, ?_, ?_⟩
  · rw [Subtype.dist_eq, dist_comm, dist_eq_norm, add_sub_cancel_left, hw1]
  · rw [Subtype.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub]
    have h4 : ((ε / 2 : ℝ) : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I =
        ((ε / 2 : ℝ) : ℂ) * (1 - Complex.I) := by ring
    have h5 : ‖(1 : ℂ) - Complex.I‖ = √2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [h4, norm_mul, hw1, h5, mul_comm]
  · rw [Subtype.dist_eq, dist_comm, dist_eq_norm, add_sub_cancel_left, hw2]

/-- **The condition that there are finitely many curves cannot be omitted** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.2.16). There is a compact geodesic metric
space `X` with two points `p`, `q` and a family of simple curves of finite length from `p` to `q`
that do not meet each other or `p`, `q` except at their ends and that cover `X`, such that `X` is
not isometric to a metric graph. -/
theorem exists_curves_forall_isEmpty_isometryEquiv : ∃ (X : Type) (_ : MetricSpace X),
    CompactSpace X ∧ IsGeodesicSpace X ∧ ∃ (p q : X) (γ : Icc (0 : ℝ) 1 → ℝ → X),
      (∀ e, ContinuousOn (γ e) (Icc 0 1)) ∧ (∀ e, γ e 0 = p) ∧ (∀ e, γ e 1 = q) ∧
      (∀ e, eVariationOn (γ e) (Icc 0 1) ≠ ∞) ∧
      (∀ e e', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ e s = γ e' t → e = e' ∧ s = t) ∧
      (∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, γ e s ≠ p ∧ γ e s ≠ q) ∧ (⋃ e, γ e '' Icc 0 1) = univ ∧
      ∀ {V E : Type*} (Γ : Multigraph V E) (ℓ : E → ℝ≥0), IsEmpty (X ≃ᵢ MetricGraph Γ ℓ) := by
  have hmem (e : Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) :
      (⟨t, e * (t * (1 - t))⟩ : ℂ) ∈ lens := by
    have h1 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)
    exact ⟨mul_nonneg e.2.1 h1, mul_le_of_le_one_left h1 e.2.2⟩
  let γ : Icc (0 : ℝ) 1 → ℝ → lens := fun e t => ⟨_, hmem e (projIcc 0 1 zero_le_one t)⟩
  have hγ (e : Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (γ e t : ℂ) = ⟨t, e * (t * (1 - t))⟩ := by
    simp only [γ, projIcc_of_mem zero_le_one ht]
  have hre (e : Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (γ e t : ℂ).re = t := by
    rw [hγ e ht]
  have him (e : Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (γ e t : ℂ).im = e * (t * (1 - t)) := by rw [hγ e ht]
  have hlip (e : Icc (0 : ℝ) 1) : LipschitzOnWith 2 (γ e) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Subtype.dist_eq, Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, hre e hs, hre e ht, him e hs, him e ht, Real.dist_eq,
      show (e : ℝ) * (s * (1 - s)) - e * (t * (1 - t)) = e * (1 - s - t) * (s - t) by ring,
      abs_mul]
    have h1 : |(e : ℝ) * (1 - s - t)| ≤ 1 := by
      rw [abs_mul]
      refine (mul_le_mul (abs_le.2 ⟨by linarith [e.2.1], e.2.2⟩) (abs_le.2 ?_) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
      exact ⟨by linarith [hs.2, ht.2], by linarith [hs.1, ht.1]⟩
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (s - t))
    rw [NNReal.coe_ofNat]
    linarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp : (0 : ℂ) ∈ lens := by simp [mem_lens]
  have hq : (1 : ℂ) ∈ lens := by simp [mem_lens]
  have hgeo : IsGeodesicSpace lens := isGeodesicSpace_of_convex convex_lens
  refine ⟨lens, inferInstance, ?_, hgeo, ⟨0, hp⟩, ⟨1, hq⟩, γ, fun e => (hlip e).continuousOn,
    fun e => ?_, fun e => ?_, fun e => ?_, fun e e' s hs t ht h => ?_, fun e s hs => ⟨?_, ?_⟩, ?_,
    fun {V E} Γ ℓ => ⟨fun Φ => ?_⟩⟩
  · refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
    · exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le
        Complex.continuous_im (Complex.continuous_re.mul
          (continuous_const.sub Complex.continuous_re)))
    · refine (isBounded_iff_forall_norm_le.2 ⟨2, fun z hz => ?_⟩)
      have h1 : 0 ≤ z.re * (1 - z.re) := hz.1.trans hz.2
      have h2 : 0 ≤ z.re := by nlinarith
      have h3 : z.re ≤ 1 := by nlinarith
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_nonneg h2, abs_of_nonneg hz.1]
      nlinarith [hz.2]
  · refine Subtype.ext ?_
    rw [hγ e h01]
    apply Complex.ext <;> simp
  · refine Subtype.ext ?_
    rw [hγ e h11]
    apply Complex.ext <;> simp
  · refine ne_top_of_le_ne_top ?_ ((hlip e).comp_eVariationOn_le (g := id) (s := Icc 0 1)
      (mapsTo_id _))
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    rw [eVariationOn_id_Icc]
    exact ENNReal.ofReal_ne_top
  · have hs' := Ioo_subset_Icc_self hs
    have ht' := Ioo_subset_Icc_self ht
    have h1 := congrArg (fun z : lens => (z : ℂ).re) h
    have h2 := congrArg (fun z : lens => (z : ℂ).im) h
    simp only [hre e hs', hre e' ht', him e hs', him e' ht'] at h1 h2
    subst h1
    exact ⟨Subtype.ext (mul_right_cancel₀ (mul_pos hs.1 (sub_pos.2 hs.2)).ne' h2), rfl⟩
  · intro h
    have h1 := congrArg (fun z : lens => (z : ℂ).re) h
    simp only [hre e (Ioo_subset_Icc_self hs), Complex.zero_re] at h1
    exact hs.1.ne' h1
  · intro h
    have h1 := congrArg (fun z : lens => (z : ℂ).re) h
    simp only [hre e (Ioo_subset_Icc_self hs), Complex.one_re] at h1
    exact hs.2.ne h1
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨z, h1, h2⟩ := z
    have h3 : 0 ≤ z.re * (1 - z.re) := h1.trans h2
    have h4 : z.re ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    refine mem_iUnion.2 ⟨⟨z.im / (z.re * (1 - z.re)), div_nonneg h1 h3, div_le_one_of_le₀ h2 h3⟩,
      z.re, h4, Subtype.ext ?_⟩
    rw [hγ _ h4]
    refine Complex.ext rfl ?_
    rcases h3.eq_or_lt with h5 | h5
    · rw [← h5] at h2
      simp only [← h5, mul_zero]
      exact le_antisymm h1 h2
    · exact div_mul_cancel₀ _ h5.ne'
  · have : Nontrivial (MetricGraph Γ ℓ) := by
      refine ⟨Φ ⟨0, hp⟩, Φ ⟨1, hq⟩, fun h => ?_⟩
      exact zero_ne_one (α := ℂ) (congrArg Subtype.val (Φ.injective h))
    obtain ⟨U, hU, hne, h⟩ := MetricGraph.exists_isOpen_add_eq (Γ := Γ) (ℓ := ℓ) fun x y => by
      rw [← Φ.apply_symm_apply x, ← Φ.apply_symm_apply y, Φ.isometry.edist_eq]
      exact edist_ne_top _ _
    obtain ⟨r, hr, x, hx, y, hy, z, hz, h1, h2, h3⟩ := exists_triangle
      (hU.preimage Φ.continuous) (hne.preimage Φ.surjective)
    have h4 := h _ hx _ hy _ hz
    simp only [Φ.isometry.edist_eq, edist_dist, h1, h2, h3, dist_comm z y, dist_comm y x,
      ← ENNReal.ofReal_add hr.le (mul_nonneg (Real.sqrt_nonneg 2) hr.le),
      ← ENNReal.ofReal_add hr.le hr.le] at h4
    have h5 : (1 : ℝ) < √2 := Real.one_lt_sqrt_two
    have h6 : √2 < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
    have h7 : r < √2 * r := lt_mul_of_one_lt_left hr h5
    rcases h4 with h4 | h4 | h4
    · rw [ENNReal.ofReal_eq_ofReal_iff hr.le (by positivity)] at h4
      linarith
    · rw [ENNReal.ofReal_eq_ofReal_iff hr.le (by positivity)] at h4
      linarith
    · rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h4
      nlinarith

end TopComb.MetricGraphs
