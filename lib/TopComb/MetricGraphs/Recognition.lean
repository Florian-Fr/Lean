module

public import TopComb.MetricCurves.HausdorffMeasure
public import TopComb.MetricCurves.NaturalParameter
public import TopComb.MetricGluing.PointwiseLipschitz
public import TopComb.MetricGraphs.Topology
import TauCeti.Analysis.ConstantSpeed

/-!
# Length spaces that are metric graphs

Let `X` be a length space that is covered by a set `V` and by simple curves of finite length with
ends in `V`, whose interiors are disjoint from each other and from `V`. If the points of `V` and the
curves form locally finite families, in particular if they are finitely many, then `X` is isometric
to the metric graph with the vertices `V` and with one edge for each curve, whose length is the
length of the curve (`exists_isometryEquiv_curveGraph`).

* `MetricGraph.isometry_of_eVariationOn`: a homeomorphism from a locally finite metric graph to a
  length space that does not increase distances and preserves the lengths of the edges is an
  isometry.
* `hausdorffMeasure_image_le_eVariationOn`: the one-dimensional Hausdorff measure of the image of a
  curve is at most its length.

## Implementation notes

The parametrization of the curves by arc length defines a bijective continuous map from the metric
graph. It is closed because the images of the edges are compact and locally finite. A
short curve in `X` between two nearby points of an edge covers the part of the edge between them,
because it is connected, so it is not shorter than this part.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 3.2.15.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti Metric MeasureTheory TopComb.LengthStructures TopComb.MetricGluing
  TopComb.MetricCurves
open scoped ENNReal NNReal Topology MeasureTheory

namespace TopComb.MetricGraphs

/-- **The Hausdorff measure of the image of a curve** is at most its length. -/
theorem hausdorffMeasure_image_le_eVariationOn {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) :
    μH[1] (γ '' Icc a b) ≤ eVariationOn γ (Icc a b) := by
  by_cases hf : eVariationOn γ (Icc a b) = ∞
  · exact hf ▸ le_top
  obtain ⟨δ, ⟨φ, -, -, hφ, he⟩, hδ⟩ := exists_natural_Icc hab hγ hf
  have h1 : γ '' Icc a b = δ '' Icc 0 (eVariationOn γ (Icc a b)).toReal := by
    rw [he.image_eq, image_comp, hφ]
  have h2 := (HasConstantSpeedOnWith.lipschitzOnWith hδ).hausdorffMeasure_image_le zero_le_one
  rw [h1]
  refine h2.trans_eq ?_
  rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal hf]
  simp

namespace MetricGraph

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}

/-! ### Connected sets in a metric graph -/

private theorem subset_image_Ioo {K : Set (MetricGraph Γ ℓ)} (hK : IsPreconnected K) {e : E}
    {r r' u : ℝ} (hr : r ∈ Icc 0 (ℓ e : ℝ)) (hr' : r' ∈ Icc 0 (ℓ e : ℝ)) (h : point Γ ℓ e r ∉ K)
    (h' : point Γ ℓ e r' ∉ K) (hu : u ∈ Ioo r r') (huK : point Γ ℓ e u ∈ K) :
    K ⊆ point Γ ℓ e '' Ioo r r' := by
  refine hK.subset_left_of_subset_union (isOpen_image_point_Ioo e hr.1 hr'.2)
    (isCompact_Icc.image (continuous_point (Γ := Γ) (ℓ := ℓ) e)).isClosed.isOpen_compl
    (v := (point Γ ℓ e '' Icc r r')ᶜ) ?_ (fun x hx => ?_) ⟨_, huK, _, hu, rfl⟩
  · exact Set.disjoint_compl_right_iff_subset.2 (image_mono Ioo_subset_Icc_self)
  · by_cases hx' : x ∈ point Γ ℓ e '' Icc r r'
    · obtain ⟨t, ht, rfl⟩ := hx'
      rcases ht.1.eq_or_lt with rfl | h1
      · exact absurd hx h
      rcases ht.2.eq_or_lt with rfl | h2
      · exact absurd hx h'
      · exact .inl ⟨t, ⟨h1, h2⟩, rfl⟩
    · exact .inr hx'

/-- A connected set that contains two points of an edge and does not contain a point of the edge
outside of the part between them contains this part. -/
theorem image_Icc_subset_of_isPreconnected {K : Set (MetricGraph Γ ℓ)} (hK : IsPreconnected K)
    {e : E} {s t r : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) (ht : t ∈ Icc 0 (ℓ e : ℝ))
    (hsK : point Γ ℓ e s ∈ K) (htK : point Γ ℓ e t ∈ K) (hr : r ∈ Ioo 0 (ℓ e : ℝ))
    (hrst : r ∉ Icc s t) (hrK : point Γ ℓ e r ∉ K) : point Γ ℓ e '' Icc s t ⊆ K := by
  rintro _ ⟨u, hu, rfl⟩
  by_contra huK
  have hsu : s < u := hu.1.lt_of_ne (by rintro rfl; exact huK hsK)
  have hut : u < t := hu.2.lt_of_ne (by rintro rfl; exact huK htK)
  have hu' : u ∈ Icc 0 (ℓ e : ℝ) := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  rcases lt_or_ge r s with h | h
  · obtain ⟨t', ht', h1⟩ :=
      subset_image_Ioo hK (Ioo_subset_Icc_self hr) hu' hrK huK ⟨h, hsu⟩ hsK htK
    have h2 := eq_of_point_eq_point ht ⟨hr.1.trans ht'.1, ht'.2.trans_le hu'.2⟩ h1.symm
    linarith [ht'.2]
  · have h : t < r := not_le.1 fun h' => hrst ⟨h, h'⟩
    obtain ⟨s', hs', h1⟩ :=
      subset_image_Ioo hK hu' (Ioo_subset_Icc_self hr) huK hrK ⟨hut, h⟩ htK hsK
    have h2 := eq_of_point_eq_point hs ⟨hu'.1.trans_lt hs'.1, hs'.2.trans hr.2⟩ h1.symm
    linarith [hs'.1]

private theorem injOn_point {e : E} {s t r : ℝ} (hs : 0 ≤ s) (ht : t ≤ ℓ e)
    (hr : r ∈ Ioo 0 (ℓ e : ℝ)) (hrst : r ∉ Icc s t) : InjOn (point Γ ℓ e) (Icc s t) := by
  intro u hu u' hu' h
  have hu0 : u ∈ Icc 0 (ℓ e : ℝ) := ⟨hs.trans hu.1, hu.2.trans ht⟩
  have hu0' : u' ∈ Icc 0 (ℓ e : ℝ) := ⟨hs.trans hu'.1, hu'.2.trans ht⟩
  by_cases h1 : u ∈ Ioo 0 (ℓ e : ℝ)
  · exact (eq_of_point_eq_point hu0' h1 h.symm).symm
  by_cases h2 : u' ∈ Ioo 0 (ℓ e : ℝ)
  · exact eq_of_point_eq_point hu0 h2 h
  have h3 {u : ℝ} (hu : u ∈ Icc 0 (ℓ e : ℝ)) (h1 : u ∉ Ioo 0 (ℓ e : ℝ)) : u = 0 ∨ u = ℓ e := by
    rcases hu.1.eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr (hu.2.antisymm (not_lt.1 fun h' => h1 ⟨h, h'⟩))
  rcases h3 hu0 h1 with rfl | rfl <;> rcases h3 hu0' h2 with rfl | rfl
  · rfl
  · exact absurd ⟨hu.1.trans hr.1.le, hr.2.le.trans hu'.2⟩ hrst
  · exact absurd ⟨hu'.1.trans hr.1.le, hr.2.le.trans hu.2⟩ hrst
  · rfl

/-- Near a point `p` all points are on a common edge with `p`, and there is a finite set `N` that
does not contain `p` and contains a point of this edge outside of the part between the points. -/
private theorem exists_finite_eventually (hfin : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e)
    (p : MetricGraph Γ ℓ) :
    ∃ N : Set (MetricGraph Γ ℓ), N.Finite ∧ p ∉ N ∧ ∀ᶠ q in 𝓝 p, q = p ∨
      ∃ e, ∃ s ∈ Icc 0 (ℓ e : ℝ), ∃ t ∈ Icc 0 (ℓ e : ℝ), ∃ r ∈ Ioo 0 (ℓ e : ℝ),
        r ∉ uIcc s t ∧ point Γ ℓ e r ∈ N ∧ p = point Γ ℓ e s ∧ q = point Γ ℓ e t := by
  have hpos' (e : E) : (0 : ℝ) < ℓ e := hpos e
  rcases eq_vertex_or_eq_point p with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
  · obtain ⟨ε, hε, hε'⟩ := hfin.hasLengthsBoundedBelow hpos v
    refine ⟨(fun p => point Γ ℓ p.1 (ℓ p.1 / 2)) '' {p : E × Bool | Γ.ends p.1 p.2 = v},
      (hfin v).image _, ?_, ?_⟩
    · rintro ⟨⟨e, b⟩, _, he⟩
      exact point_ne_vertex ⟨half_pos (hpos' e), half_lt_self (hpos' e)⟩ v he
    · filter_upwards [eball_mem_nhds (vertex Γ ℓ v)
        (ENNReal.coe_pos.2 (half_pos hε))] with q hq
      rw [mem_eball, edist_comm] at hq
      rcases eq_vertex_or_exists_of_edist_lt hε' (hq.trans_le
        (ENNReal.coe_le_coe.2 (half_le_self zero_le))) with rfl | ⟨e, b, t, ht, hb, rfl, h⟩
      · exact .inl rfl
      · have h1 : |t - endParam ℓ e b| < ℓ e / 2 := by
          rw [h, ← ENNReal.ofReal_coe_nnreal] at hq
          have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 hq
          have h3 : (ε : ℝ) ≤ ℓ e := hε' e b hb
          push_cast at h2
          linarith
        refine .inr ⟨e, _, endParam_mem e b, t, Ioo_subset_Icc_self ht, ℓ e / 2,
          ⟨half_pos (hpos' e), half_lt_self (hpos' e)⟩, ?_, ⟨(e, b), hb, rfl⟩, ?_, rfl⟩
        · rw [abs_lt] at h1
          rw [mem_uIcc]
          have := hpos' e
          cases b
          · rw [endParam_false] at h1 ⊢
            rintro (h | h) <;> linarith [h.1, h.2]
          · rw [endParam_true] at h1 ⊢
            rintro (h | h) <;> linarith [h.1, h.2]
        · rw [point_endParam, hb]
  · have hs0 := hs.1
    have hr : s / 2 ∈ Ioo 0 (ℓ e : ℝ) := ⟨half_pos hs0, (half_lt_self hs0).trans hs.2⟩
    refine ⟨{point Γ ℓ e (s / 2)}, finite_singleton _, fun h => ?_, ?_⟩
    · have := eq_of_point_eq_point (Ioo_subset_Icc_self hs) hr h
      linarith
    · filter_upwards [image_point_mem_nhds hs (Ioi_mem_nhds (half_lt_self hs0))] with q hq
      obtain ⟨t, ⟨ht, hst⟩, rfl⟩ := hq
      refine .inr ⟨e, s, Ioo_subset_Icc_self hs, t, Ioo_subset_Icc_self ht, s / 2, hr, ?_, rfl, rfl,
        rfl⟩
      rw [mem_uIcc]
      have : s / 2 < t := hst
      rintro (h | h) <;> linarith [h.1, h.2]

/-! ### Isometries from a metric graph -/

/-- **A criterion for isometries.** Let `Φ` be a homeomorphism from a locally finite metric graph
with positive lengths to a length space that does not increase distances. If `Φ` preserves the
lengths of the parts of the edges, then `Φ` is an isometry. -/
theorem isometry_of_eVariationOn {X : Type*} [EMetricSpace X] [IsLengthSpace X]
    (hfin : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e) (Φ : MetricGraph Γ ℓ ≃ₜ X)
    (hF : LipschitzWith 1 Φ) (hlen : ∀ e, ∀ s ∈ Icc 0 (ℓ e : ℝ), ∀ t ∈ Icc 0 (ℓ e : ℝ), s ≤ t →
      ENNReal.ofReal (t - s) ≤ eVariationOn (fun u => Φ (point Γ ℓ e u)) (Icc s t)) :
    Isometry Φ := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have key : LipschitzWith 1 Φ.symm := by
    refine lipschitzWith_of_eventually one_ne_zero fun x => ?_
    obtain ⟨p, rfl⟩ := Φ.surjective x
    obtain ⟨N, hN, hpN, hev⟩ := exists_finite_eventually hfin hpos p
    obtain ⟨δ, hδ, hδN⟩ := EMetric.mem_nhds_iff.1
      ((hN.image Φ).isClosed.isOpen_compl.mem_nhds (x := Φ p) (by
        rintro ⟨q, hq, h⟩
        exact hpN (Φ.injective h ▸ hq)))
    have hev' : ∀ᶠ y in 𝓝 (Φ p), Φ.symm y = p ∨ _ :=
      (Φ.symm.continuous.tendsto (Φ p)).eventually (by rwa [Φ.symm_apply_apply])
    filter_upwards [hev', eball_mem_nhds (Φ p) hδ] with y hy hyδ
    obtain ⟨q, rfl⟩ := Φ.surjective y
    rw [Φ.symm_apply_apply] at hy ⊢
    rw [Φ.symm_apply_apply, ENNReal.coe_one, one_mul]
    rcases hy with rfl | ⟨e, s, hs, t, ht, r, hr, hrst, hrN, rfl, rfl⟩
    · simp
    refine le_of_forall_gt fun c hc => ?_
    rw [mem_eball, edist_comm] at hyδ
    obtain ⟨σ, hσ, hσc⟩ := IsLengthSpace.exists_eVariationOn_lt (lt_min hc hyδ)
    refine lt_of_le_of_lt ?_ (hσc.trans_le (min_le_left _ _))
    -- The preimage of the curve contains the part of the edge between the points.
    set K := Φ.symm '' (σ '' Icc 0 1) with hKdef
    have hK : IsPreconnected K := (isPreconnected_Icc.image _ hσ.continuousOn).image _
      Φ.symm.continuous.continuousOn
    have hsK : point Γ ℓ e s ∈ K :=
      ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, hσ.source⟩, Φ.symm_apply_apply _⟩
    have htK : point Γ ℓ e t ∈ K :=
      ⟨_, ⟨1, right_mem_Icc.2 zero_le_one, hσ.target⟩, Φ.symm_apply_apply _⟩
    have hrK : point Γ ℓ e r ∉ K := by
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      refine hδN (?_ : σ u ∈ eball (Φ (point Γ ℓ e s)) δ) ⟨_, hrN, by rw [← h, Φ.apply_symm_apply]⟩
      rw [mem_eball, edist_comm, ← hσ.source]
      exact (eVariationOn.edist_le σ (left_mem_Icc.2 zero_le_one) hu).trans_lt
        (hσc.trans_le (min_le_right _ _))
    have main {s t : ℝ} (hst : s ≤ t) (hs : s ∈ Icc 0 (ℓ e : ℝ)) (ht : t ∈ Icc 0 (ℓ e : ℝ))
        (hsK : point Γ ℓ e s ∈ K) (htK : point Γ ℓ e t ∈ K) (hrst : r ∉ Icc s t) :
        edist (point Γ ℓ e s) (point Γ ℓ e t) ≤ eVariationOn σ (Icc 0 1) := by
      have h1 := image_Icc_subset_of_isPreconnected hK hs ht hsK htK hr hrst hrK
      have hinj : InjOn (fun u => Φ (point Γ ℓ e u)) (Icc s t) :=
        Φ.injective.comp_injOn (injOn_point hs.1 ht.2 hr hrst)
      calc edist (point Γ ℓ e s) (point Γ ℓ e t) ≤ ENNReal.ofReal (t - s) := by
            refine (edist_point_point_le e s t).trans_eq ?_
            rw [edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
        _ ≤ eVariationOn (fun u => Φ (point Γ ℓ e u)) (Icc s t) := hlen e s hs t ht hst
        _ = μH[1] ((fun u => Φ (point Γ ℓ e u)) '' Icc s t) :=
            hinj.isSimpleOn.eVariationOn_eq_hausdorffMeasure
              (Φ.continuous.comp (continuous_point e)).continuousOn
        _ ≤ μH[1] (σ '' Icc 0 1) := by
            refine measure_mono ?_
            rintro _ ⟨u, hu, rfl⟩
            obtain ⟨y, hy, h2⟩ := h1 (mem_image_of_mem _ hu)
            have h3 : y = Φ (point Γ ℓ e u) := by rw [← h2, Φ.apply_symm_apply]
            rwa [h3] at hy
        _ ≤ eVariationOn σ (Icc 0 1) :=
            hausdorffMeasure_image_le_eVariationOn zero_le_one hσ.continuousOn
    rcases le_total s t with hst | hst
    · exact main hst hs ht hsK htK (by rwa [uIcc_of_le hst] at hrst)
    · rw [edist_comm]
      exact main hst ht hs htK hsK (by rwa [uIcc_of_ge hst] at hrst)
  intro x y
  refine le_antisymm (by simpa using hF x y) ?_
  simpa using key (Φ x) (Φ y)

end MetricGraph

/-! ### Length spaces that are covered by curves -/

section Curves

variable {X : Type*} {V : Set X} {E : Type*} {γ : E → ℝ → X}

/-- The graph with the vertices `V` and an edge for each curve `γ e` on `[0, 1]`, from `γ e 0` to
`γ e 1`. -/
def curveGraph (h0 : ∀ e, γ e 0 ∈ V) (h1 : ∀ e, γ e 1 ∈ V) : Multigraph V E where
  ends e b := if b then ⟨γ e 1, h1 e⟩ else ⟨γ e 0, h0 e⟩

variable [EMetricSpace X]

/-- The lengths of the curves `γ e` on `[0, 1]`. -/
def curveLength (γ : E → ℝ → X) (e : E) : ℝ≥0 := (eVariationOn (γ e) (Icc 0 1)).toNNReal

/-- **Length spaces that are metric graphs** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.2.15). Let `X` be a length space, `V` a set of points and `γ e` curves
of finite length on `[0, 1]` with ends in `V`. Suppose that the curves have no self-intersections
and do not meet each other or `V` except at their ends, that they cover the complement of `V`, and
that every point has a neighbourhood that meets only finitely many curves and points of `V`. Then
`X` is isometric to the metric graph of the curves. The isometry is the inclusion on `V` and maps
the edge `e` onto the curve `γ e`. The conditions of local finiteness hold if `V` and `E` are
finite. -/
theorem exists_isometryEquiv_curveGraph [IsLengthSpace X]
    (hV : LocallyFinite fun v : V => ({(v : X)} : Set X))
    (hE : LocallyFinite fun e => γ e '' Icc 0 1)
    (hc : ∀ e, ContinuousOn (γ e) (Icc 0 1)) (h0 : ∀ e, γ e 0 ∈ V) (h1 : ∀ e, γ e 1 ∈ V)
    (hlen : ∀ e, eVariationOn (γ e) (Icc 0 1) ≠ ∞)
    (hinj : ∀ e e', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ e s = γ e' t → e = e' ∧ s = t)
    (hdisj : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, γ e s ∉ V) (hcov : Vᶜ ⊆ ⋃ e, γ e '' Icc 0 1) :
    ∃ Φ : MetricGraph (curveGraph h0 h1) (curveLength γ) ≃ᵢ X,
      (∀ v, Φ (.vertex _ _ v) = v) ∧
        ∀ e, (fun t => Φ (.point _ _ e t)) '' Icc 0 (curveLength γ e) = γ e '' Icc 0 1 := by
  choose c hc1 hc2 using fun e => exists_natural_Icc zero_le_one (hc e) (hlen e)
  choose φ hφc hφm hφi hφe using hc1
  have hL (e : E) : (eVariationOn (γ e) (Icc 0 1)).toReal = curveLength γ e := rfl
  simp only [hL] at hφi hc2
  have hφ0 (e : E) : φ e 0 = 0 := by
    obtain ⟨t, ht, h⟩ := (hφi e).symm ▸ left_mem_Icc.2 (NNReal.coe_nonneg (curveLength γ e))
    exact le_antisymm (h ▸ hφm e (left_mem_Icc.2 zero_le_one) ht ht.1)
      ((hφi e ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one) : φ e 0 ∈ Icc _ _).1)
  have hφ1 (e : E) : φ e 1 = curveLength γ e := by
    obtain ⟨t, ht, h⟩ := (hφi e).symm ▸ right_mem_Icc.2 (NNReal.coe_nonneg (curveLength γ e))
    exact le_antisymm (hφi e ▸ mem_image_of_mem _ (right_mem_Icc.2 zero_le_one) : φ e 1 ∈ Icc _ _).2
      (h ▸ hφm e ht (right_mem_Icc.2 zero_le_one) ht.2)
  have hcim (e : E) : c e '' Icc 0 (curveLength γ e) = γ e '' Icc 0 1 := by
    rw [(hφe e).image_eq, image_comp, hφi]
  -- A parameter in the interior comes from a parameter in the interior.
  have hint (e : E) {s : ℝ} (hs : s ∈ Ioo 0 (curveLength γ e : ℝ)) :
      ∃ t ∈ Ioo (0 : ℝ) 1, φ e t = s ∧ γ e t = c e s := by
    obtain ⟨t, ht, rfl⟩ := (hφi e).symm ▸ Ioo_subset_Icc_self hs
    refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, rfl, hφe e ht⟩
    · rintro rfl
      exact hs.1.ne' (hφ0 e)
    · rintro rfl
      exact hs.2.ne (hφ1 e)
  have hpos (e : E) : 0 < curveLength γ e := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have h2 := (ENNReal.toNNReal_eq_zero_iff _).1 h
    have h3 := eVariationOn.edist_le (γ e) (s := Icc 0 1) (x := 1 / 3) (y := 2 / 3)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    rw [h2.resolve_right (hlen e), nonpos_iff_eq_zero, edist_eq_zero] at h3
    have := (hinj e e _ ⟨by norm_num, by norm_num⟩ _ ⟨by norm_num, by norm_num⟩ h3).2
    norm_num at this
  let F : MetricGraph (curveGraph h0 h1) (curveLength γ) → X :=
    MetricGraph.lift _ _ Subtype.val c (fun e => HasConstantSpeedOnWith.lipschitzOnWith (hc2 e))
      (fun e => by
        have h := hφe e (left_mem_Icc.2 zero_le_one)
        rw [Function.comp_apply, hφ0] at h
        exact h.symm)
      (fun e => by
        have h := hφe e (right_mem_Icc.2 zero_le_one)
        rw [Function.comp_apply, hφ1] at h
        exact h.symm)
  have hFv (v : V) : F (.vertex _ _ v) = v := rfl
  have hFp (e : E) {t : ℝ} (ht : t ∈ Icc 0 (curveLength γ e : ℝ)) : F (.point _ _ e t) = c e t :=
    MetricGraph.lift_point e ht
  have hF : LipschitzWith 1 F := MetricGraph.lipschitzWith_lift
  have hbij : F.Bijective := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · rcases MetricGraph.eq_vertex_or_eq_point x with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩ <;>
      rcases MetricGraph.eq_vertex_or_eq_point y with ⟨w, rfl⟩ | ⟨e', t, ht, rfl⟩
      · rw [hFv, hFv] at hxy
        rw [Subtype.ext hxy]
      · rw [hFv, hFp e' (Ioo_subset_Icc_self ht)] at hxy
        obtain ⟨t', ht', -, h⟩ := hint e' ht
        exact absurd (h.trans hxy.symm ▸ v.2) (hdisj e' t' ht')
      · rw [hFv, hFp e (Ioo_subset_Icc_self hs)] at hxy
        obtain ⟨s', hs', -, h⟩ := hint e hs
        exact absurd (h.trans hxy ▸ w.2) (hdisj e s' hs')
      · rw [hFp e (Ioo_subset_Icc_self hs), hFp e' (Ioo_subset_Icc_self ht)] at hxy
        obtain ⟨s', hs', rfl, h⟩ := hint e hs
        obtain ⟨t', ht', rfl, h'⟩ := hint e' ht
        obtain ⟨rfl, rfl⟩ := hinj e e' s' hs' t' ht' (h.trans (hxy.trans h'.symm))
        rfl
    · by_cases hx : x ∈ V
      · exact ⟨.vertex _ _ ⟨x, hx⟩, rfl⟩
      · obtain ⟨e, he⟩ := mem_iUnion.1 (hcov hx)
        rw [← hcim e] at he
        obtain ⟨t, ht, rfl⟩ := he
        exact ⟨_, hFp e ht⟩
  have hclosed : IsClosedMap F := by
    intro A hA
    have h2 : F '' A = ⋃ i : V ⊕ E, Sum.elim (fun v => F '' (A ∩ {.vertex _ _ v}))
        (fun e => F '' (A ∩ .point _ _ e '' Icc 0 (curveLength γ e))) i := by
      rw [iUnion_sumElim, ← image_iUnion, ← image_iUnion, ← image_union, ← inter_iUnion,
        ← inter_iUnion, ← inter_union_distrib_left, inter_eq_left.2]
      intro x _
      rcases MetricGraph.eq_vertex_or_eq_point x with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
      · exact .inl (mem_iUnion.2 ⟨v, rfl⟩)
      · exact .inr (mem_iUnion.2 ⟨e, s, Ioo_subset_Icc_self hs, rfl⟩)
    rw [h2]
    refine LocallyFinite.isClosed_iUnion ?_ ?_
    · refine (hV.sumElim hE).subset ?_
      rintro (v | e)
      · rintro _ ⟨_, ⟨-, rfl⟩, rfl⟩
        exact rfl
      · rintro _ ⟨_, ⟨-, t, ht, rfl⟩, rfl⟩
        rw [hFp e ht]
        exact (hcim e).subset (mem_image_of_mem _ ht)
    · rintro (v | e)
      · exact ((isCompact_singleton.inter_left hA).image hF.continuous).isClosed
      · exact (((isCompact_Icc.image (MetricGraph.continuous_point e)).inter_left hA).image
          hF.continuous).isClosed
  have hfin : IsLocallyFinite (curveGraph h0 h1) := by
    intro v
    refine ((hE.point_finite (v : X)).prod (finite_univ (α := Bool))).subset ?_
    rintro ⟨e, b⟩ (rfl : _ = v)
    refine ⟨?_, trivial⟩
    cases b
    · exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  let Φ := Equiv.toHomeomorphOfContinuousClosed (.ofBijective F hbij) hF.continuous hclosed
  have hiso : Isometry F := by
    refine MetricGraph.isometry_of_eVariationOn hfin hpos Φ hF fun e s hs t ht hst => ?_
    have h2 := hc2 e hs ht
    rw [inter_eq_right.2 (Icc_subset_Icc hs.1 ht.2), NNReal.coe_one, one_mul] at h2
    rw [← h2]
    refine (eVariationOn.eq_of_eqOn fun u hu => ?_).ge
    exact hFp e ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  refine ⟨.mk (.ofBijective F hbij) hiso, hFv, fun e => ?_⟩
  rw [← hcim e]
  exact image_congr fun t ht => hFp e ht

end Curves

end TopComb.MetricGraphs
