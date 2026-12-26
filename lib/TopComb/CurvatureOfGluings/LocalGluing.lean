module

public import TopComb.CurvatureOfGluings.TreesAndGraphs
public import TopComb.MetricGluing.TwoSpaces
import TopComb.ModelSpaces.ProductComparison

/-!
# Gluing along a common convex set with local curvature bounds

The gluing theorem of Yu. G. Reshetnyak for spaces of curvature at most `κ`, where the comparison of
triangles is only required near every point. The spaces are glued along a common complete set that
is locally convex. The theorem in the large (`isCATSpace_metricQuotient_commonRel`) is applied to
small balls around a common point.

* `curvatureLE_of_iUnion`: a space that is the union of subsets of curvature at most `κ`, any two of
  which are glued along the same closed set `C`, has curvature at most `κ`. The number of subsets is
  arbitrary; the comparison has to hold in balls of a common radius around each point of `C`.
* `curvatureLE_glueSpace`: two spaces of curvature at most `κ`, glued along isometric copies of a
  complete space that are locally convex.
* `curvatureLE_glueSpace_of_isMetricallyConvex`: two complete spaces of curvature at most `κ`, glued
  along convex subsets, which need not be closed.
* `curvatureLE_metricQuotient_commonRel`: arbitrary families, with a common radius;
  `curvatureLE_metricQuotient_commonRel_of_finite`: finite families.

No local compactness is used.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 9.1.5.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999, Chapter II.11.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricGluing
  TopComb.MetricCoverings TopComb.MetricCones
open scoped ENNReal Topology

namespace TopComb.CurvatureOfGluings

variable {κ : ℝ}

/-- The intersection of a complete set with a closed set is complete. -/
private theorem _root_.IsComplete.of_isClosed_inter {X : Type*} [UniformSpace X] {A B : Set X}
    (hA : IsComplete A) (hB : IsClosed B) : IsComplete (A ∩ B) := fun f hf hle => by
  obtain ⟨x, hx, hfx⟩ := hA f hf (hle.trans (Filter.principal_mono.2 inter_subset_left))
  exact ⟨x, ⟨hx, isClosed_iff_clusterPt.1 hB x (hf.1.mono
    (le_inf hfx (hle.trans (Filter.principal_mono.2 inter_subset_right))))⟩, hfx⟩

/-! ### Convexity near a point -/

section Convex

variable {X : Type*} [MetricSpace X] {A : Set X} {p : X}

/-- The set `A` is **convex near `p`**: there is a ball around `p` such that `A` contains every
point between two points of `A` in this ball. -/
def IsConvexNear (A : Set X) (p : X) : Prop :=
  ∃ r > 0, ∀ x ∈ A ∩ ball p r, ∀ y ∈ A ∩ ball p r, ∀ m, dist x m + dist m y = dist x y → m ∈ A

/-- Let `A` be a subset of a space of curvature at most `κ`, and let points of `A` near `p` be
joined by geodesic segments in `A`. Then the closure of `A` is convex near `p`. The point `p` need
not belong to `A`. -/
theorem isConvexNear_closure (κ : ℝ) [CurvatureLE κ X] (h : ∃ ε > 0, ∀ x ∈ A ∩ ball p ε,
    ∀ y ∈ A ∩ ball p ε, ∃ γ : ℝ → X, IsGeodesicSegment γ x y ∧ MapsTo γ (Icc 0 1) A) :
    IsConvexNear (closure A) p := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨r₁, hr₁, hcat⟩ := CurvatureLE.exists_ball (κ := κ) p
  obtain ⟨r₂, hr₂, hper⟩ := exists_ball_perimeter_lt κ p
  have h0 : 0 < min ε (min r₁ r₂) := by positivity
  refine ⟨min ε (min r₁ r₂) / 3, by positivity, fun x hx y hy m hm => ?_⟩
  set r := min ε (min r₁ r₂)
  have hr1 : ball p r ⊆ ball p ε := ball_subset_ball (min_le_left _ _)
  have hr2 : ball p r ⊆ ball p r₁ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : ball p r ⊆ ball p r₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hr4 : ball p (r / 3) ⊆ ball p r := ball_subset_ball (by linarith)
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hd | hd
  · rw [← hd] at hm
    have : dist x m = 0 := le_antisymm (by linarith [dist_nonneg (x := m) (y := y)]) dist_nonneg
    exact dist_eq_zero.1 this ▸ hx.1
  obtain ⟨a, haA, ha⟩ := mem_closure_iff_seq_limit.1 hx.1
  obtain ⟨b, hbA, hb⟩ := mem_closure_iff_seq_limit.1 hy.1
  let t : ℝ := dist x m / dist x y
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hd).2
    (by linarith [dist_nonneg (x := m) (y := y)])⟩
  have ht1 : t * dist x y = dist x m := div_mul_cancel₀ _ hd.ne'
  have ht2 : (1 - t) * dist x y = dist m y := by rw [sub_mul, one_mul, ht1]; linarith
  have hab : ∀ᶠ n in Filter.atTop, a n ∈ ball p (r / 3) ∧ b n ∈ ball p (r / 3) :=
    (ha.eventually (isOpen_ball.mem_nhds hx.2)).and (hb.eventually (isOpen_ball.mem_nhds hy.2))
  have hc (n : ℕ) : ∃ c, a n ∈ ball p (r / 3) ∧ b n ∈ ball p (r / 3) → c ∈ A ∩ ball p r ∧
      dist (a n) c = t * dist (a n) (b n) ∧ dist c (b n) = (1 - t) * dist (a n) (b n) := by
    by_cases hn : a n ∈ ball p (r / 3) ∧ b n ∈ ball p (r / 3)
    · obtain ⟨γ, hγ, hγA⟩ := h _ ⟨haA n, hr1 (hr4 hn.1)⟩ _ ⟨hbA n, hr1 (hr4 hn.2)⟩
      refine ⟨γ t, fun _ => ⟨⟨hγA ht, ?_⟩, hγ.dist_source_apply ht, hγ.dist_apply_target ht⟩⟩
      have h1 := hγ.dist_source_apply ht
      have h2 := hγ.dist_apply_target ht
      have h3 := dist_triangle_right (a n) (b n) p
      have h4 := dist_triangle_left (γ t) p (a n)
      have h5 := dist_triangle (γ t) (b n) p
      have h6 := mem_ball.1 hn.1
      have h7 := mem_ball.1 hn.2
      rw [mem_ball]
      linarith
    · exact ⟨p, fun h => absurd h hn⟩
  choose c hc using hc
  have hdab := ha.dist hb
  have hac : Filter.Tendsto (fun n => dist (a n) (c n)) Filter.atTop (𝓝 (dist x m)) := by
    rw [← ht1]
    exact (hdab.const_mul t).congr' (hab.mono fun n hn => (hc n hn).2.1.symm)
  have hcb : Filter.Tendsto (fun n => dist (c n) (b n)) Filter.atTop (𝓝 (dist m y)) := by
    rw [← ht2]
    exact (hdab.const_mul (1 - t)).congr' (hab.mono fun n hn => (hc n hn).2.2.symm)
  have hcx : Filter.Tendsto (fun n => dist (c n) x) Filter.atTop (𝓝 (dist x m)) := by
    refine tendsto_of_tendsto_of_dist hac ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.1 ha)
    rw [dist_comm (a n) (c n)]
    exact dist_dist_dist_le_right _ _ _
  have hcy : Filter.Tendsto (fun n => dist (c n) y) Filter.atTop (𝓝 (dist m y)) := by
    refine tendsto_of_tendsto_of_dist hcb ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.1 hb)
    exact dist_dist_dist_le_right _ _ _
  have hp {n : ℕ} (hn : a n ∈ ball p (r / 3) ∧ b n ∈ ball p (r / 3)) :
      √κ * (dist x y + dist y (c n) + dist (c n) x) < 2 * π :=
    hper x (hr3 (hr4 hx.2)) y (hr3 (hr4 hy.2)) _ (hr3 (hc n hn).1.2)
  have hself : IsModelTriangle κ (dist x m) (dist x m + dist m y) (dist m y) := by
    have h1 : √κ * (dist x y + dist y m + dist m x) < 2 * π := by
      obtain ⟨n, hn⟩ := hab.exists
      refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt (hp hn)
      rw [dist_comm y m, dist_comm m x, dist_comm y (c n)]
      linarith [dist_triangle_left x y (c n)]
    simpa only [dist_comm m x] using isModelTriangle_dist_add hm h1
  have hlim := ModelSpaces.tendsto_cevianDist hself dist_nonneg dist_nonneg hcx hcy
    (hab.mono fun n hn => isModelTriangle_dist_add hm (hp hn))
  rw [hself.cevianDist_self] at hlim
  have hcm : Filter.Tendsto c Filter.atTop (𝓝 m) := by
    refine tendsto_iff_dist_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (.of_forall fun _ => dist_nonneg) (hab.mono fun n hn => ?_))
    exact hcat.dist_le (hr2 (hr4 hx.2)) (hr2 (hr4 hy.2)) (hr2 (hc n hn).1.2) hm (hp hn)
  exact mem_closure_of_tendsto hcm (hab.mono fun n hn => (hc n hn).1.1)

/-- In a space of curvature at most `κ` the closure of a convex set is convex near every point. -/
theorem isConvexNear_closure_of_isMetricallyConvex (κ : ℝ) [CurvatureLE κ X]
    (hA : IsMetricallyConvex A) (p : X) : IsConvexNear (closure A) p :=
  isConvexNear_closure κ ⟨1, one_pos, fun x hx y hy =>
    isMetricallyConvex_iff_isGeodesicSegment.1 hA x hx.1 y hy.1⟩

/-- In a space of curvature at most `κ` a closed locally convex set is convex near each of its
points. -/
theorem isConvexNear_of_isLocallyMetricallyConvex (κ : ℝ) [CurvatureLE κ X]
    (hA : IsLocallyMetricallyConvex A) (hc : IsClosed A) (hp : p ∈ A) : IsConvexNear A p := by
  obtain ⟨U, hU, h⟩ := hA p hp
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  have := isConvexNear_closure (A := A) (p := p) κ ⟨ε, hε, fun x hx y hy => ?_⟩
  · rwa [hc.closure_eq] at this
  obtain ⟨γ, hγ, hm, hl⟩ := h x ⟨hεU ⟨hx.2, hx.1⟩, hx.1⟩ y ⟨hεU ⟨hy.2, hy.1⟩, hy.1⟩
  obtain ⟨δ, hδ, -, hδl⟩ := exists_isCurveJoining_subtype (p := ⟨x, hx.1⟩) (q := ⟨y, hy.1⟩)
    hγ hm
  obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment_of_eVariationOn_eq hδ (hδl.trans hl)
  exact ⟨fun t => σ t, hσ.comp_isometry isometry_subtype_coe, fun t _ => (σ t).2⟩

end Convex

/-! ### Unions of subsets -/

section Sets

variable {ι Y : Type*} [MetricSpace Y] {W : ι → Set Y} {C : Set Y}

/-- A number `s > 0` below `r` such that balls of radius `s` in the plane of curvature `κ` are
convex. -/
private theorem exists_small_radius (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s, 0 < s ∧ s < r ∧ √κ * s < π / 2 := by
  have h1 := sqrt_nonneg κ
  refine ⟨min (r / 2) (π / 4 / (√κ + 1)), by positivity,
    (min_le_left _ _).trans_lt (half_lt_self hr), ?_⟩
  calc √κ * min (r / 2) (π / 4 / (√κ + 1)) ≤ (√κ + 1) * (π / 4 / (√κ + 1)) := by
        gcongr
        · linarith
        · exact min_le_right _ _
    _ = π / 4 := by field_simp
    _ < π / 2 := by linarith [pi_pos]

/-- The comparison near a point of the common set. -/
private theorem exists_isCATOn_of_mem (hU : ⋃ i, W i = univ) (hCW : ∀ i, C ⊆ W i)
    (hinf : Pairwise fun i j => ∀ x ∈ W i, ∀ z ∈ W j, ∀ ε > 0,
      ∃ c ∈ C, dist x c + dist c z < dist x z + ε)
    {p : Y} (hp : p ∈ C) {r : ℝ} (hr : 0 < r)
    (hcat : ∀ i, IsCATOn κ (ball (⟨p, hCW i hp⟩ : W i) r))
    (hcomp : IsComplete (C ∩ closedBall p r))
    (hconv : ∀ x ∈ C ∩ ball p r, ∀ y ∈ C ∩ ball p r, ∀ m, dist x m + dist m y = dist x y → m ∈ C) :
    ∃ U ∈ 𝓝 p, IsCATOn κ U := by
  obtain ⟨R, hR, hRr, hR'⟩ := exists_small_radius κ hr
  let X (i : ι) : Type _ := ↥(closedBall (⟨p, hCW i hp⟩ : W i) R)
  let Z : Type _ := ↥(C ∩ closedBall p R)
  have hball {x : Y} (hx : x ∈ C ∩ closedBall p R) : x ∈ C ∩ ball p r :=
    ⟨hx.1, closedBall_subset_ball hRr hx.2⟩
  have : CompleteSpace Z := by
    have h1 : C ∩ closedBall p R = C ∩ closedBall p r ∩ closedBall p R := by
      rw [inter_assoc, inter_eq_right.2 (closedBall_subset_closedBall hRr.le)]
    refine completeSpace_coe_iff_isComplete.2 ?_
    rw [h1]
    exact hcomp.of_isClosed_inter isClosed_closedBall
  have : Nonempty Z := ⟨⟨p, hp, mem_closedBall_self hR.le⟩⟩
  have (i : ι) : IsCATSpace κ (X i) := isCATSpace_closedBall (hcat i) hR.le hRr hR'
  let Φ (i : ι) (z : Z) : X i := ⟨⟨z, hCW i z.2.1⟩, z.2.2⟩
  have hΦ (i : ι) : Isometry (Φ i) := fun _ _ => rfl
  have hC (i : ι) : IsConvexBelow κ (range (Φ i)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ - m hm
    exact ⟨⟨m.1.1, hconv x (hball x.2) y (hball y.2) m.1.1 hm, m.2⟩, rfl⟩
  let _ := commonMetricSpace Φ
  have hG : IsCATSpace κ (MetricQuotient (commonRel Φ)) :=
    isCATSpace_metricQuotient_commonRel hΦ hC
  let g (i : ι) (x : X i) : MetricQuotient (commonRel Φ) := .mk _ (.mk i x)
  have hΦ' (i j : ι) (z z' : Z) : edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z') := rfl
  have hg (i : ι) (x y : X i) : edist (g i x) (g i y) = edist x.1.1 y.1.1 :=
    isometry_mk_commonRel hΦ' i x y
  have hg' {i j : ι} (h : i ≠ j) (x : X i) (y : X j) :
      edist (g i x) (g j y) = ⨅ z : Z, edist x.1.1 (z : Y) + edist (z : Y) y.1.1 :=
    gluingEDist_commonRel_of_ne hΦ' h x y
  have hle (i j : ι) (x : X i) (y : X j) : edist x.1.1 y.1.1 ≤ edist (g i x) (g j y) := by
    by_cases h : i = j
    · subst h
      exact (hg i x y).ge
    · rw [hg' h]
      exact le_iInf fun z => edist_triangle _ _ _
  have hsurj (q : MetricQuotient (commonRel Φ)) : ∃ x : Σ i, X i, g x.1 x.2 = q := by
    obtain ⟨q, rfl⟩ := MetricQuotient.mk_surjective q
    exact ⟨⟨q.1, q.2⟩, rfl⟩
  choose s hs using hsurj
  let F (q : MetricQuotient (commonRel Φ)) : Y := (s q).2.1.1
  have hF (i : ι) (x : X i) : F (g i x) = x.1.1 := by
    have := hle _ _ (s (g i x)).2 x
    rw [hs, edist_self] at this
    exact edist_le_zero.1 this
  obtain ⟨i₀, -⟩ := mem_iUnion.1 (hU.symm.subset (mem_univ p))
  let o (i : ι) : X i := ⟨⟨p, hCW i hp⟩, mem_closedBall_self hR.le⟩
  have ho (i : ι) : g i (o i) = g i₀ (o i₀) :=
    MetricQuotient.mk_eq_of_rel (commonRel_mk Φ i i₀ ⟨p, hp, mem_closedBall_self hR.le⟩)
  have hFo : F (g i₀ (o i₀)) = p := hF i₀ _
  have hnear {i j : ι} {x : X i} {y : X j} (hx : dist x.1.1 p < R / 4) (hy : dist y.1.1 p < R / 4) :
      edist (g i x) (g j y) ≤ edist x.1.1 y.1.1 := by
    by_cases h : i = j
    · subst h
      exact (hg i x y).le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨c, hc, h1⟩ := hinf h x.1.1 x.1.2 y.1.1 y.1.2 (min ε (R / 4)) (by positivity)
    have h2 := min_le_left (ε : ℝ) (R / 4)
    have h3 := min_le_right (ε : ℝ) (R / 4)
    have h4 : dist c p ≤ R := by
      have := dist_triangle_left c p x.1.1
      have := dist_triangle_right x.1.1 y.1.1 p
      linarith [dist_nonneg (x := c) (y := y.1.1)]
    rw [hg' h]
    refine iInf_le_of_le ⟨c, hc, h4⟩ ?_
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add dist_nonneg ε.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdo (i : ι) (x : X i) : edist (g i x) (g i₀ (o i₀)) = edist x.1.1 p := by
    rw [← ho i, hg]
  have hloc : IsLocalIsometryAt F (g i₀ (o i₀)) := by
    refine isLocalIsometryAt_iff_exists_eball.2 ⟨.ofReal (R / 4), by simpa using hR,
      fun a ha b hb => ?_, subset_antisymm ?_ fun q hq => ?_⟩
    · rw [← hs a, ← hs b, hF, hF]
      rw [← hs a, mem_eball, hdo, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at ha
      rw [← hs b, mem_eball, hdo, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hb
      exact le_antisymm (hle _ _ _ _) (hnear ha hb)
    · rintro _ ⟨a, ha, rfl⟩
      rw [← hs a, mem_eball, hdo] at ha
      rwa [hFo, mem_eball]
    · rw [hFo, mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hq
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.symm.subset (mem_univ q))
      have hq' : dist q p ≤ R := by linarith
      refine ⟨g i ⟨⟨q, hi⟩, hq'⟩, ?_, hF i _⟩
      rw [mem_eball, hdo, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact hq
  have := (ModelSpaces.exists_isCATOn_iff_of_isLocalIsometryAt hloc).1
    (CurvatureLE.exists_isCATOn (κ := κ) _)
  rwa [hFo] at this

/-- **Gluing along a common set, with local curvature bounds.** Let `Y` be the union of sets `W i`
that contain the closed set `C`, and let the distance of points in different sets be the infimum of
`d(x, c) + d(c, z)` for `c ∈ C`. If the sets `W i` have curvature at most `κ` for the distance of
`Y`, then `Y` has curvature at most `κ`, provided that every point `p ∈ C` has a radius `r > 0` such
that

* the comparison of triangles holds in the balls of radius `r` around `p` in all sets `W i`,
* the part of `C` in the closed ball of radius `r` is complete,
* `C` contains all points between two of its points in the ball of radius `r`.

The set of indices is arbitrary. -/
theorem curvatureLE_of_iUnion [∀ i, CurvatureLE κ (W i)] (hU : ⋃ i, W i = univ)
    (hCW : ∀ i, C ⊆ W i) (hC : IsClosed C)
    (hinf : Pairwise fun i j => ∀ x ∈ W i, ∀ z ∈ W j, ∀ ε > 0,
      ∃ c ∈ C, dist x c + dist c z < dist x z + ε)
    (h : ∀ p, ∀ hp : p ∈ C, ∃ r > 0, (∀ i, IsCATOn κ (ball (⟨p, hCW i hp⟩ : W i) r)) ∧
      IsComplete (C ∩ closedBall p r) ∧
      ∀ x ∈ C ∩ ball p r, ∀ y ∈ C ∩ ball p r, ∀ m, dist x m + dist m y = dist x y → m ∈ C) :
    CurvatureLE κ Y := by
  refine ⟨fun p => ?_⟩
  by_cases hp : p ∈ C
  · obtain ⟨r, hr, h1, h2, h3⟩ := h p hp
    exact exists_isCATOn_of_mem hU hCW hinf hp hr h1 h2 h3
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.symm.subset (mem_univ p))
  obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.1 hC.isOpen_compl p hp
  have hsub : ball p δ ⊆ W i := fun q hq => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.symm.subset (mem_univ q))
    by_cases hij : i = j
    · exact hij ▸ hj
    rw [mem_ball'] at hq
    obtain ⟨c, hc, h1⟩ := hinf hij p hi q hj (δ - dist p q) (by linarith)
    refine absurd hc (hδC ?_)
    rw [mem_ball']
    linarith [dist_nonneg (x := c) (y := q)]
  have hloc : IsLocalIsometryAt (Subtype.val : W i → Y) ⟨p, hi⟩ := by
    refine ⟨Subtype.val ⁻¹' ball p δ, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds p hδ), ?_, fun _ _ _ _ => rfl⟩
    rw [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
    exact isOpen_ball
  exact (ModelSpaces.exists_isCATOn_iff_of_isLocalIsometryAt hloc).1
    (CurvatureLE.exists_isCATOn (κ := κ) _)

end Sets

/-! ### Two spaces -/

section Embedding

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}

/-- An isometric embedding maps balls in which the comparison holds to such balls of the image. -/
private theorem isCATOn_ball_range (hf : Isometry f) {x : X} {r : ℝ} (h : IsCATOn κ (ball x r))
    {p : range f} (hp : f x = p) : IsCATOn κ (ball p r) := by
  let e := hf.isometryEquivOnRange
  have h1 := h.image one_pos (f := e) (by simp [e.dist_eq]) e.surjective
  have h2 : e x = p := Subtype.ext hp
  rwa [e.image_ball, h2, one_pow, div_one] at h1

private theorem curvatureLE_range (hf : Isometry f) [CurvatureLE κ X] : CurvatureLE κ (range f) :=
  hf.isometryEquivOnRange.symm.isLocalIsometry.curvatureLE κ

private theorem isCompact_image_preimage [ProperSpace X] (hf : Isometry f) (p : Y) (r : ℝ) :
    IsCompact (f '' (f ⁻¹' closedBall p r)) :=
  (Metric.isCompact_of_isClosed_isBounded (isClosed_closedBall.preimage hf.continuous)
    (hf.antilipschitzWith.isBounded_preimage isBounded_closedBall)).image hf.continuous

end Embedding

section TwoSpaces

variable {X₁ X₂ Z : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace Z] [Nonempty Z]
  {Φ : Z → X₁} {Ψ : Z → X₂} (hΦ : Isometry Φ) (hΨ : Isometry Ψ)

/-- The common part of the two theorems on glued spaces. -/
private theorem curvatureLE_glueSpace_aux [CurvatureLE κ X₁] [CurvatureLE κ X₂]
    (h₁ : ∀ x ∈ closure (range Φ), IsConvexNear (closure (range Φ)) x)
    (h₂ : ∀ x ∈ closure (range Ψ), IsConvexNear (closure (range Ψ)) x)
    (hL : closure (range (toGlueL hΦ hΨ ∘ Φ)) ⊆ range (toGlueL hΦ hΨ))
    (hR : closure (range (toGlueL hΦ hΨ ∘ Φ)) ⊆ range (toGlueR hΦ hΨ))
    (hcomp : IsComplete (closure (range (toGlueL hΦ hΨ ∘ Φ)))) :
    CurvatureLE κ (GlueSpace hΦ hΨ) := by
  have iL := toGlueL_isometry hΦ hΨ
  have iR := toGlueR_isometry hΦ hΨ
  set C := closure (range (toGlueL hΦ hΨ ∘ Φ)) with hCdef
  have hC' : C = closure (range (toGlueR hΦ hΨ ∘ Ψ)) := by
    rw [hCdef]
    congr 2
    exact funext (toGlueL_eq_toGlueR hΦ hΨ)
  have eL (x : X₁) : toGlueL hΦ hΨ x ∈ C ↔ x ∈ closure (range Φ) := by
    rw [iL.isUniformInducing.isInducing.closure_eq_preimage_closure_image, ← range_comp]; rfl
  have eR (x : X₂) : toGlueR hΦ hΨ x ∈ C ↔ x ∈ closure (range Ψ) := by
    rw [iR.isUniformInducing.isInducing.closure_eq_preimage_closure_image, ← range_comp, hC']; rfl
  let W (b : Bool) : Set (GlueSpace hΦ hΨ) :=
    if b then range (toGlueL hΦ hΨ) else range (toGlueR hΦ hΨ)
  have : ∀ b, CurvatureLE κ (W b) := by
    rintro (- | -)
    exacts [curvatureLE_range iR, curvatureLE_range iL]
  have hCW : ∀ b, C ⊆ W b := by
    rintro (- | -)
    exacts [hR, hL]
  have hLR (x : X₁) (y : X₂) (ε : ℝ) (hε : 0 < ε) : ∃ c ∈ C,
      dist (toGlueL hΦ hΨ x) c + dist c (toGlueR hΦ hΨ y) <
        dist (toGlueL hΦ hΨ x) (toGlueR hΦ hΨ y) + ε := by
    obtain ⟨z, hz⟩ := exists_dist_add_dist_lt_dist_toGlue hΦ hΨ x y hε
    refine ⟨toGlueL hΦ hΨ (Φ z), subset_closure ⟨z, rfl⟩, ?_⟩
    rwa [iL.dist_eq, toGlueL_eq_toGlueR, iR.dist_eq, dist_comm (Ψ z)]
  refine curvatureLE_of_iUnion (W := W) (C := C) (eq_univ_of_forall fun p => ?_) hCW
    isClosed_closure ?_ fun p hp => ?_
  · rcases (range_toGlueL_union_range_toGlueR hΦ hΨ).symm.subset (mem_univ p) with h | h
    exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩]
  · rintro (- | -) (- | -) hij
    · exact absurd rfl hij
    · rintro _ ⟨y, rfl⟩ _ ⟨x, rfl⟩ ε hε
      obtain ⟨c, hc, h⟩ := hLR x y ε hε
      refine ⟨c, hc, ?_⟩
      rw [dist_comm _ c, dist_comm (toGlueR hΦ hΨ y), dist_comm c (toGlueL hΦ hΨ x), add_comm]
      exact h
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ε hε
      exact hLR x y ε hε
    · exact absurd rfl hij
  obtain ⟨x, hx⟩ := hL hp
  obtain ⟨y, hy⟩ := hR hp
  obtain ⟨r₁, hr₁, c₁⟩ := CurvatureLE.exists_ball (κ := κ) x
  obtain ⟨r₂, hr₂, c₂⟩ := CurvatureLE.exists_ball (κ := κ) y
  obtain ⟨s₁, hs₁, d₁⟩ := h₁ x ((eL x).1 (by rwa [hx]))
  obtain ⟨s₂, hs₂, d₂⟩ := h₂ y ((eR y).1 (by rwa [hy]))
  set r := min (min r₁ r₂) (min s₁ s₂)
  have h1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : r ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : r ≤ s₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, by positivity, ?_, hcomp.of_isClosed_inter isClosed_closedBall, ?_⟩
  · rintro (- | -)
    · exact isCATOn_ball_range iR (c₂.mono (ball_subset_ball h2)) hy
    · exact isCATOn_ball_range iL (c₁.mono (ball_subset_ball h1)) hx
  · rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ m hm
    rcases (range_toGlueL_union_range_toGlueR hΦ hΨ).symm.subset (mem_univ m) with
      ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨a, rfl⟩ := hL ha
      obtain ⟨b, rfl⟩ := hL hb
      rw [← hx, mem_ball, iL.dist_eq] at ha' hb'
      rw [iL.dist_eq, iL.dist_eq, iL.dist_eq] at hm
      exact (eL m).2 (d₁ a ⟨(eL a).1 ha, ha'.trans_le h3⟩ b ⟨(eL b).1 hb, hb'.trans_le h3⟩ m hm)
    · obtain ⟨a, rfl⟩ := hR ha
      obtain ⟨b, rfl⟩ := hR hb
      rw [← hy, mem_ball, iR.dist_eq] at ha' hb'
      rw [iR.dist_eq, iR.dist_eq, iR.dist_eq] at hm
      exact (eR m).2 (d₂ a ⟨(eR a).1 ha, ha'.trans_le h4⟩ b ⟨(eR b).1 hb, hb'.trans_le h4⟩ m hm)

/-- **The gluing theorem of Reshetnyak with local curvature bounds** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Theorem 9.1.21). If two spaces of curvature at most `κ`
are glued along complete subsets that are isometric to each other and locally convex, then the
result has curvature at most `κ`. The two spaces need neither be complete nor locally compact. -/
theorem curvatureLE_glueSpace [CurvatureLE κ X₁] [CurvatureLE κ X₂] [CompleteSpace Z]
    (h₁ : IsLocallyMetricallyConvex (range Φ)) (h₂ : IsLocallyMetricallyConvex (range Ψ)) :
    CurvatureLE κ (GlueSpace hΦ hΨ) := by
  have c₁ : IsClosed (range Φ) := hΦ.isClosedEmbedding.isClosed_range
  have c₂ : IsClosed (range Ψ) := hΨ.isClosedEmbedding.isClosed_range
  have hi := (toGlueL_isometry hΦ hΨ).comp hΦ
  have c := hi.isClosedEmbedding.isClosed_range.closure_eq
  refine curvatureLE_glueSpace_aux hΦ hΨ (fun x hx => ?_) (fun x hx => ?_) ?_ ?_ ?_
  · rw [c₁.closure_eq] at hx ⊢
    exact isConvexNear_of_isLocallyMetricallyConvex κ h₁ c₁ hx
  · rw [c₂.closure_eq] at hx ⊢
    exact isConvexNear_of_isLocallyMetricallyConvex κ h₂ c₂ hx
  · rw [c]
    exact range_comp_subset_range _ _
  · rw [c]
    rintro _ ⟨z, rfl⟩
    exact ⟨Ψ z, (toGlueL_eq_toGlueR hΦ hΨ z).symm⟩
  · rw [c]
    exact hi.isUniformInducing.isComplete_range

/-- **The gluing theorem of Reshetnyak for complete spaces** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 9.1.21): two complete spaces of curvature at most `κ`
are glued along convex sets that are isometric to each other. The sets need not be closed; in the
glued metric space their closures are identified. -/
theorem curvatureLE_glueSpace_of_isMetricallyConvex [CurvatureLE κ X₁] [CurvatureLE κ X₂]
    [CompleteSpace X₁] [CompleteSpace X₂] (h₁ : IsMetricallyConvex (range Φ))
    (h₂ : IsMetricallyConvex (range Ψ)) : CurvatureLE κ (GlueSpace hΦ hΨ) := by
  have cL := (toGlueL_isometry hΦ hΨ).isUniformInducing.isComplete_range
  have cR := (toGlueR_isometry hΦ hΨ).isUniformInducing.isComplete_range
  have hL := cL.isClosed.closure_subset_iff.2 (range_comp_subset_range Φ (toGlueL hΦ hΨ))
  refine curvatureLE_glueSpace_aux hΦ hΨ
    (fun x _ => isConvexNear_closure_of_isMetricallyConvex κ h₁ x)
    (fun x _ => isConvexNear_closure_of_isMetricallyConvex κ h₂ x) hL ?_ ?_
  · refine cR.isClosed.closure_subset_iff.2 ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨Ψ z, (toGlueL_eq_toGlueR hΦ hΨ z).symm⟩
  · rw [← inter_eq_right.2 hL]
    exact cL.of_isClosed_inter isClosed_closure

/-- Two complete spaces glued along isometric subsets form a complete space. The subsets need not be
closed. -/
theorem completeSpace_glueSpace [CompleteSpace X₁] [CompleteSpace X₂] :
    CompleteSpace (GlueSpace hΦ hΨ) := by
  refine completeSpace_of_isComplete_univ ?_
  rw [← range_toGlueL_union_range_toGlueR hΦ hΨ]
  exact (toGlueL_isometry hΦ hΨ).isUniformInducing.isComplete_range.union
    (toGlueR_isometry hΦ hΨ).isUniformInducing.isComplete_range

/-- Two proper spaces glued along isometric subsets form a proper space. -/
theorem properSpace_glueSpace [ProperSpace X₁] [ProperSpace X₂] :
    ProperSpace (GlueSpace hΦ hΨ) := by
  have iL := toGlueL_isometry hΦ hΨ
  have iR := toGlueR_isometry hΦ hΨ
  refine ⟨fun p r => ?_⟩
  have h' := (isCompact_image_preimage iL p r).union (isCompact_image_preimage iR p r)
  rwa [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
    range_toGlueL_union_range_toGlueR, inter_univ] at h'

end TwoSpaces

/-! ### Families -/

section Families

variable {ι Z : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [MetricSpace Z] [CompleteSpace Z]
  [Nonempty Z] {Φ : ∀ i, Z → X i}

/-- **Gluing a family of spaces with local curvature bounds.** Let `Z` be a nonempty complete space
with isometric embeddings `Φ i` into spaces `X i` of curvature at most `κ`, for any set of indices.
Let every `z ∈ Z` have a radius `r > 0` such that for all `i` the comparison of triangles holds in
the ball of radius `r` around `Φ i z`, and this image of `Z` contains the points between two of its
points in the ball. Then the space obtained by gluing all `X i` along the images of `Z` has
curvature at most `κ`. -/
theorem curvatureLE_metricQuotient_commonRel [∀ i, CurvatureLE κ (X i)]
    (hΦ : ∀ i, Isometry (Φ i))
    (h : ∀ z, ∃ r > 0, ∀ i, IsCATOn κ (ball (Φ i z) r) ∧
      ∀ a ∈ range (Φ i) ∩ ball (Φ i z) r, ∀ b ∈ range (Φ i) ∩ ball (Φ i z) r,
        ∀ m, dist a m + dist m b = dist a b → m ∈ range (Φ i)) :
    letI := commonMetricSpace Φ
    CurvatureLE κ (MetricQuotient (commonRel Φ)) := by
  let _ := commonMetricSpace Φ
  have hΦ' (i j : ι) (z z' : Z) : edist (Φ i z) (Φ i z') = edist (Φ j z) (Φ j z') := by
    rw [(hΦ i).edist_eq, (hΦ j).edist_eq]
  let f (i : ι) (x : X i) : MetricQuotient (commonRel Φ) := .mk _ (.mk i x)
  have hf (i : ι) : Isometry (f i) := isometry_mk_commonRel hΦ' i
  have hz (i j : ι) (z : Z) : f i (Φ i z) = f j (Φ j z) :=
    MetricQuotient.mk_eq_of_rel (commonRel_mk Φ i j z)
  have hU : ⋃ i, range (f i) = univ := eq_univ_of_forall fun p => by
    obtain ⟨p, rfl⟩ := MetricQuotient.mk_surjective p
    exact mem_iUnion.2 ⟨p.1, p.2, rfl⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨fun p => ?_⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 (hU.symm.subset (mem_univ p))
    exact hι.elim i
  have h₀ : Isometry fun z => f i₀ (Φ i₀ z) := (hf i₀).comp (hΦ i₀)
  have hCW (i : ι) : (range fun z => f i₀ (Φ i₀ z)) ⊆ range (f i) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨Φ i z, hz i i₀ z⟩
  have : ∀ i, CurvatureLE κ (range (f i)) := fun i => curvatureLE_range (hf i)
  refine curvatureLE_of_iUnion (W := fun i => range (f i)) hU hCW
    h₀.isClosedEmbedding.isClosed_range ?_ ?_
  · rintro i j hij _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ε hε
    have h1 : edist (f i x) (f j y) = ⨅ z, edist x (Φ i z) + edist (Φ j z) y :=
      gluingEDist_commonRel_of_ne hΦ' hij x y
    have h2 : ⨅ z, edist x (Φ i z) + edist (Φ j z) y < edist (f i x) (f j y) + .ofReal ε := by
      rw [← h1]
      exact ENNReal.lt_add_right (edist_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨z, h3⟩ := iInf_lt_iff.1 h2
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    dsimp only
    rw [hz i₀ i, (hf i).dist_eq, hz i j, (hf j).dist_eq]
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add dist_nonneg hε.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h3
    exact h3
  · rintro _ ⟨z, rfl⟩
    obtain ⟨r, hr, h⟩ := h z
    refine ⟨r, hr, fun i => isCATOn_ball_range (hf i) (h i).1 (hz i i₀ z),
      h₀.isUniformInducing.isComplete_range.of_isClosed_inter isClosed_closedBall, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨b, rfl⟩, hb⟩ m hm
    obtain ⟨i, m, rfl⟩ := mem_iUnion.1 (hU.symm.subset (mem_univ m))
    dsimp only at ha hb hm
    rw [mem_ball, hz i₀ i, hz i₀ i, (hf i).dist_eq] at ha hb
    rw [hz i₀ i, hz i₀ i, (hf i).dist_eq, (hf i).dist_eq, (hf i).dist_eq] at hm
    obtain ⟨c, rfl⟩ := (h i).2 _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨b, rfl⟩, hb⟩ m hm
    exact ⟨c, hz i₀ i c⟩

/-- **Gluing finitely many spaces with local curvature bounds**: for finite families of spaces of
curvature at most `κ`, glued along isometric copies of a complete space, it suffices that these are
locally convex. -/
theorem curvatureLE_metricQuotient_commonRel_of_finite [Finite ι] [∀ i, CurvatureLE κ (X i)]
    (hΦ : ∀ i, Isometry (Φ i)) (h : ∀ i, IsLocallyMetricallyConvex (range (Φ i))) :
    letI := commonMetricSpace Φ
    CurvatureLE κ (MetricQuotient (commonRel Φ)) := by
  refine curvatureLE_metricQuotient_commonRel hΦ fun z => ?_
  choose r hr hcat using fun i => CurvatureLE.exists_ball (κ := κ) (Φ i z)
  choose s hs hconv using fun i => isConvexNear_of_isLocallyMetricallyConvex κ (h i)
    (hΦ i).isClosedEmbedding.isClosed_range ⟨z, rfl⟩
  obtain ⟨t, ht, ht'⟩ : ∃ t > 0, ∀ i, t ≤ min (r i) (s i) := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => min (r i) (s i))
      exact ⟨_, lt_min (hr i) (hs i), fun j => hi.trans_le (ciInf_le (finite_range _).bddBelow j)⟩
  refine ⟨t, ht, fun i => ⟨(hcat i).mono (ball_subset_ball ((ht' i).trans (min_le_left _ _))),
    fun a ha b hb => ?_⟩⟩
  have hsub := ball_subset_ball (x := Φ i z) ((ht' i).trans (min_le_right _ _))
  exact hconv i a ⟨ha.1, hsub ha.2⟩ b ⟨hb.1, hsub hb.2⟩

end Families

end TopComb.CurvatureOfGluings
