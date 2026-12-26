module

public import TopComb.CurvatureOfGluings.Bouquets
public import TopComb.GromovHyperbolic.RealTrees
public import TopComb.MetricGraphs.Topology

/-!
# The curvature of trees and graphs

* `isCATSpace_of_isRealTree`: a real tree is a CAT(κ) space for every real number `κ`. In
  particular this holds for segments (`isCATSpace_Icc`) and for bouquets of segments.
* `curvatureLE_metricGraph`: a connected metric graph such that the lengths of the edges at every
  vertex are bounded below by a positive number, for example a locally finite connected graph, has
  curvature at most `κ` for every real number `κ`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.2.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.GromovHyperbolic
  TopComb.MetricGraphs TopComb.MetricGraphs.MetricGraph
open scoped ENNReal Topology NNReal

namespace TopComb.CurvatureOfGluings

/-! ### Trees -/

section Trees

variable {κ a b p q : ℝ}

/-- The triangle inequality in a comparison triangle. -/
theorem sub_le_cevianDist (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : √κ * a ≤ π) (hp' : √κ * p ≤ π) : a - p ≤ cevianDist κ a b p q := by
  have ha0 := h.nonneg₁
  rcases le_total a p with hap | hap
  · linarith [cevianDist_nonneg κ a b p q]
  · refine (hav_le_hav_iff (κ := κ) (sub_nonneg.2 hap) (cevianDist_nonneg _ _ _ _ _) ?_
      (sqrt_mul_cevianDist_le _ _ _ _ _)).1 ?_
    · exact (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans ha
    · rw [h.hav_cevianDist hp hq]
      have := mul_nonneg (mul_nonneg h.sn_nonneg₁ (sn_nonneg hp hp')) h.compHav_nonneg
      linarith

/-- A geodesic space in which the triangles are degenerate, in the sense that the distance of `z`
from a point of the side `[x, y]` is as small as the triangle inequality permits, is a CAT(κ) space
for every `κ`. -/
theorem isCATSpace_of_forall_dist_le_max {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
    (h : ∀ x y z m : X, dist x m + dist m y = dist x y →
      dist z m ≤ max (dist z x - dist x m) (dist z y - dist m y)) (κ : ℝ) : IsCATSpace κ X := by
  refine ⟨⟨fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun {x y z m} _ _ _ hm hp => (h x y z m hm).trans (max_le ?_ ?_)⟩⟩
  all_goals
    have h0 := isModelTriangle_dist_add hm hp
    have hb {d : ℝ} (hd : 2 * d ≤ dist x y + dist y z + dist z x) : √κ * d ≤ π := by
      have := mul_le_mul_of_nonneg_left hd (sqrt_nonneg κ)
      linarith
    have e1 := dist_triangle x z y
    have e2 := dist_triangle z y x
    have e3 := dist_triangle y x z
    have e4 := dist_nonneg (x := x) (y := m)
    have e5 := dist_nonneg (x := m) (y := y)
    rw [dist_comm x z] at e1
    rw [dist_comm y x] at e2 e3
    rw [dist_comm x z] at e3
  · exact sub_le_cevianDist h0 dist_nonneg dist_nonneg (hb (by linarith [dist_comm y z]))
      (hb (by linarith [dist_comm y z]))
  · rw [h0.cevianDist_swap dist_nonneg dist_nonneg]
    have h1 : IsModelTriangle κ (dist z y) (dist m y + dist x m) (dist z x) := by
      rw [add_comm]
      exact h0.rotate.swap
    exact sub_le_cevianDist h1 dist_nonneg dist_nonneg (hb (by linarith [dist_comm y z]))
      (hb (by linarith [dist_comm y z]))

/-- **Real trees are CAT(κ) spaces** for every real number `κ`. -/
theorem isCATSpace_of_isRealTree {X : Type*} [MetricSpace X] (h : IsRealTree X) (κ : ℝ) :
    IsCATSpace κ X := by
  have := h.isGeodesicSpace
  refine isCATSpace_of_forall_dist_le_max (fun x y z m hm => ?_) κ
  have h1 := h.isGromovHyperbolicWith.dist_add_dist_le (x := z) (y := m) (z := x) (w := y)
  rw [mul_zero, add_zero] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith [dist_comm m x])

/-- **Segments are CAT(κ) spaces** for every real number `κ`. -/
theorem isCATSpace_Icc (κ c d : ℝ) : IsCATSpace κ (Icc c d) := by
  refine isCATSpace_of_isRealTree ((isRealTree_iff_preconnectedSpace _).2 ⟨?_, ?_⟩) κ
  · exact isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  · exact isometry_subtype_coe.isGromovHyperbolicWith isGromovHyperbolicWith_zero_real

end Trees

/-! ### Graphs -/

section Graphs

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}

/-- The parameter of the point at the distance `s` from the end `b` of the edge `e`. -/
private def halfParam (ℓ : E → ℝ≥0) (e : E) (b : Bool) (s : ℝ) : ℝ := if b then ℓ e - s else s

private theorem halfParam_mem {e : E} {b : Bool} {s : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) :
    halfParam ℓ e b s ∈ Icc 0 (ℓ e : ℝ) := by
  cases b
  · exact hs
  · exact ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩

private theorem point_halfParam_zero (e : E) (b : Bool) :
    point Γ ℓ e (halfParam ℓ e b 0) = vertex Γ ℓ (Γ.ends e b) := by
  cases b
  · simp [halfParam]
  · simp [halfParam]

/-- The two bounds for the parameter of a point near an end of an edge. -/
private theorem le_halfParam {e : E} {b : Bool} {s r : ℝ} (hs : s ∈ Icc 0 r) (hr : 4 * r ≤ ℓ e) :
    s ≤ halfParam ℓ e b s ∧ s ≤ ℓ e - halfParam ℓ e b s ∧
      (3 * r ≤ halfParam ℓ e b s ∨ 3 * r ≤ ℓ e - halfParam ℓ e b s) := by
  have h1 := hs.1
  have h2 := hs.2
  cases b
  · simp only [halfParam, Bool.false_eq_true, ite_false]
    exact ⟨le_rfl, by linarith, .inr (by linarith)⟩
  · simp only [halfParam, ite_true]
    exact ⟨by linarith, by linarith, .inl (by linarith)⟩

/-- Points on different half-edges, at distances `s, s' ≤ r` from the ends, have at least the
distance `s + s'` if the edges have length at least `4 r`. -/
private theorem add_le_edist_point {e e' : E} {b b' : Bool} {s s' r : ℝ} (hs : s ∈ Icc 0 r)
    (hs' : s' ∈ Icc 0 r) (hr : 4 * r ≤ ℓ e) (hr' : 4 * r ≤ ℓ e') (hne : (e, b) ≠ (e', b')) :
    ENNReal.ofReal (s + s') ≤
      edist (point Γ ℓ e (halfParam ℓ e b s)) (point Γ ℓ e' (halfParam ℓ e' b' s')) := by
  have h1 := hs.1
  have h2 := hs.2
  have h3 := hs'.1
  have h4 := hs'.2
  have hm : halfParam ℓ e b s ∈ Icc 0 (ℓ e : ℝ) := halfParam_mem ⟨h1, by linarith⟩
  have hm' : halfParam ℓ e' b' s' ∈ Icc 0 (ℓ e' : ℝ) := halfParam_mem ⟨h3, by linarith⟩
  obtain ⟨a1, a2, -⟩ := le_halfParam (ℓ := ℓ) (b := b) hs hr
  obtain ⟨b1, b2, -⟩ := le_halfParam (ℓ := ℓ) (b := b') hs' hr'
  have hv (w : V) : ENNReal.ofReal s' ≤
      edist (vertex Γ ℓ w) (point Γ ℓ e' (halfParam ℓ e' b' s')) := by
    rw [edist_comm, edist_point_vertex e' hm' w]
    exact le_min ((ENNReal.ofReal_le_ofReal b1).trans le_self_add)
      ((ENNReal.ofReal_le_ofReal b2).trans le_self_add)
  rw [ENNReal.ofReal_add h1 h3]
  have key : ENNReal.ofReal s + ENNReal.ofReal s' ≤
      min (ENNReal.ofReal (halfParam ℓ e b s) +
          edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e' (halfParam ℓ e' b' s')))
        (ENNReal.ofReal (ℓ e - halfParam ℓ e b s) +
          edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e' (halfParam ℓ e' b' s'))) :=
    le_min (add_le_add (ENNReal.ofReal_le_ofReal a1) (hv _))
      (add_le_add (ENNReal.ofReal_le_ofReal a2) (hv _))
  by_cases hee : e = e'
  · subst hee
    rw [edist_point_point e hm hm']
    refine le_min ?_ key
    rw [← ENNReal.ofReal_add h1 h3]
    refine ENNReal.ofReal_le_ofReal ?_
    cases b <;> cases b'
    · exact absurd rfl hne
    · simp only [halfParam, Bool.false_eq_true, ite_false, ite_true]
      rw [abs_sub_comm]
      exact (by linarith : s + s' ≤ ℓ e - s' - s).trans (le_abs_self _)
    · simp only [halfParam, Bool.false_eq_true, ite_false, ite_true]
      exact (by linarith : s + s' ≤ ℓ e - s - s').trans (le_abs_self _)
    · exact absurd rfl hne
  · rwa [edist_point_point_of_ne hee hm]

/-- The points of a half-edge near its end have the distances of a segment. -/
private theorem edist_point_halfParam {e : E} {b : Bool} {s s' r : ℝ} (hs : s ∈ Icc 0 r)
    (hs' : s' ∈ Icc 0 r) (hr : 4 * r ≤ ℓ e) :
    edist (point Γ ℓ e (halfParam ℓ e b s)) (point Γ ℓ e (halfParam ℓ e b s')) =
      ENNReal.ofReal |s - s'| := by
  have h1 := hs.1
  have h2 := hs.2
  have h3 := hs'.1
  have h4 := hs'.2
  have hd : |halfParam ℓ e b s - halfParam ℓ e b s'| = |s - s'| := by
    cases b
    · rfl
    · simp only [halfParam, ite_true, sub_sub_sub_cancel_left]
      exact abs_sub_comm _ _
  rw [edist_point_point_of_le e (halfParam_mem ⟨h1, by linarith⟩)
    (halfParam_mem ⟨h3, by linarith⟩), hd]
  rw [hd]
  have : |s - s'| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- A neighbourhood that is isometric to a CAT(κ) space gives the local condition. -/
theorem exists_isCATOn_of_range_mem_nhds {X Y : Type*} [MetricSpace X] [MetricSpace Y] {κ : ℝ}
    [IsCATSpace κ Y] {f : Y → X} (hf : Isometry f) {x : X} (hx : range f ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, IsCATOn κ U := by
  have : IsCATSpace κ (range f) := .of_isometryEquiv hf.isometryEquivOnRange
  exact exists_isCATOn_of_mem_nhds hx

/-- **Graphs have curvature at most `κ`** for every real number `κ` (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Example 4.2.4): this holds for connected metric graphs
such that the lengths of the edges at every vertex are bounded below by a positive number. -/
theorem curvatureLE_metricGraph (h : IsConnected Γ) (hℓ : HasLengthsBoundedBelow Γ ℓ) (κ : ℝ) :
    letI := metricSpace Γ ℓ h
    CurvatureLE κ (MetricGraph Γ ℓ) := by
  let _ := metricSpace Γ ℓ h
  refine ⟨fun x => ?_⟩
  obtain ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩ := eq_vertex_or_eq_point x
  · obtain ⟨ε, hε, hεℓ⟩ := hℓ v
    have hε : 0 < (ε : ℝ) := hε
    let r : ℝ := ε / 4
    have hr0 : 0 < r := by positivity
    have hr {p : E × Bool} (hp : Γ.ends p.1 p.2 = v) : 4 * r ≤ ℓ p.1 := by
      have : (ε : ℝ) ≤ ℓ p.1 := hεℓ _ _ hp
      change 4 * ((ε : ℝ) / 4) ≤ _
      linarith
    let I := {p : E × Bool // Γ.ends p.1 p.2 = v}
    let G (i : I) (s : Icc (0 : ℝ) r) : MetricGraph Γ ℓ :=
      point Γ ℓ i.1.1 (halfParam ℓ i.1.1 i.1.2 s)
    -- the points near `v`
    have hnear {y : MetricGraph Γ ℓ} (hy : edist (vertex Γ ℓ v) y < ENNReal.ofReal r) :
        y = vertex Γ ℓ v ∨ ∃ i s, G i s = y := by
      have hrε : ENNReal.ofReal r ≤ ε := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by change (ε : ℝ) / 4 ≤ ε; linarith)
      obtain h1 | ⟨e, b, t, ht, hb, rfl, h1⟩ :=
        eq_vertex_or_exists_of_edist_lt hεℓ (hy.trans_le hrε)
      · exact .inl h1
      · rw [h1, ENNReal.ofReal_lt_ofReal_iff hr0] at hy
        refine .inr ⟨⟨(e, b), hb⟩, ⟨|t - endParam ℓ e b|, abs_nonneg _, hy.le⟩, ?_⟩
        change point Γ ℓ e (halfParam ℓ e b |t - endParam ℓ e b|) = _
        congr 1
        cases b
        · simp only [halfParam, Bool.false_eq_true, ite_false, endParam_false, sub_zero,
            abs_of_pos ht.1]
        · simp only [halfParam, ite_true, endParam_true]
          rw [abs_of_neg (sub_neg.2 ht.2)]
          ring
    have hball : eball (vertex Γ ℓ v) (ENNReal.ofReal r) ∈ 𝓝 (vertex Γ ℓ v) :=
      eball_mem_nhds _ (ENNReal.ofReal_pos.2 hr0)
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
    · -- an isolated vertex
      have := isCATSpace_Icc κ 0 0
      have : Subsingleton (Icc (0 : ℝ) 0) := by
        rw [Icc_self]
        infer_instance
      refine exists_isCATOn_of_range_mem_nhds (Y := Icc (0 : ℝ) 0) (f := fun _ => vertex Γ ℓ v)
        isometry_subsingleton
        (Filter.mem_of_superset hball fun y hy => ?_)
      rcases hnear (mem_eball'.1 hy) with rfl | ⟨i, -⟩
      · exact ⟨⟨0, by simp⟩, rfl⟩
      · exact hI.elim i
    -- the star with center `v`
    let o : Icc (0 : ℝ) r := ⟨0, le_rfl, hr0.le⟩
    have hGo (i : I) : G i o = vertex Γ ℓ v := (point_halfParam_zero _ _).trans (by rw [i.2])
    have hGd (i : I) (s s' : Icc (0 : ℝ) r) : dist (G i s) (G i s') = dist s s' := by
      rw [dist_edist, edist_point_halfParam s.2 s'.2 (hr i.2), ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl
    have hG (i j : I) (s s' : Icc (0 : ℝ) r) : dist (G i s) (G j s') =
        dist (MetricBouquet.mk (fun _ : I => o) i s) (MetricBouquet.mk (fun _ : I => o) j s') := by
      by_cases hij : i = j
      · subst hij
        rw [hGd, MetricBouquet.dist_mk]
      · rw [MetricBouquet.dist_mk_of_ne hij]
        refine le_antisymm ?_ ?_
        · refine (dist_triangle _ (vertex Γ ℓ v) _).trans ?_
          rw [← hGo i, hGd, hGo i, ← hGo j, hGd]
        · have h1 : dist s o + dist o s' = (s : ℝ) + s' := by
            rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub,
              abs_neg, abs_of_nonneg s.2.1, abs_of_nonneg s'.2.1]
          rw [h1, ← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist]
          exact add_le_edist_point s.2 s'.2 (hr i.2) (hr j.2) fun h => hij (Subtype.ext h)
    have (i : I) : IsCATSpace κ (Icc (0 : ℝ) r) := isCATSpace_Icc κ 0 r
    choose g s hgs using MetricBouquet.exists_mk (a := fun _ : I => o)
    have hF : Isometry fun p : MetricBouquet (fun _ : I => o) => G (g p) (s p) :=
      Isometry.of_dist_eq fun p q => by rw [hG, hgs, hgs]
    have hmk (i : I) (t : Icc (0 : ℝ) r) :
        G i t ∈ range fun p : MetricBouquet (fun _ : I => o) => G (g p) (s p) :=
      ⟨MetricBouquet.mk (fun _ : I => o) i t, dist_eq_zero.1 (by rw [hG, hgs, dist_self])⟩
    refine exists_isCATOn_of_range_mem_nhds hF (Filter.mem_of_superset hball fun y hy => ?_)
    rcases hnear (mem_eball'.1 hy) with rfl | ⟨i, t, rfl⟩
    · exact hGo i₀ ▸ hmk i₀ o
    · exact hmk i t
  · let δ : ℝ := min (min t (ℓ e - t)) (ℓ e / 4)
    have hδ : 0 < δ := lt_min (lt_min ht.1 (sub_pos.2 ht.2)) (by linarith [ht.1, ht.2])
    have h1 : δ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ ℓ e - t := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : δ ≤ ℓ e / 4 := min_le_right _ _
    have := isCATSpace_Icc κ (t - δ) (t + δ)
    refine exists_isCATOn_of_range_mem_nhds (Y := Icc (t - δ) (t + δ))
      (f := fun s => point Γ ℓ e s) (fun s s' => ?_) ?_
    · have h4 : |(s : ℝ) - s'| ≤ 2 * δ :=
        abs_le.2 ⟨by linarith [s.2.1, s'.2.2], by linarith [s.2.2, s'.2.1]⟩
      rw [edist_point_point_of_le e ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
        ⟨by linarith [s'.2.1], by linarith [s'.2.2]⟩ (by linarith), Subtype.edist_eq, edist_dist,
        Real.dist_eq]
    · refine Filter.mem_of_superset (image_point_mem_nhds ht
        (Icc_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ))) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs.2⟩, rfl⟩

end Graphs

end TopComb.CurvatureOfGluings
