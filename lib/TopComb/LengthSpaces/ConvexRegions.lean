module

public import TopComb.LengthSpaces.Hadamard
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Geodesics near a given geodesic in locally convex spaces

A subset `U` of a metric space is called a convex region here if its points are joined by geodesic
segments, these lie in `U`, and the distance between two segments, both parametrized proportionally
to arc length on `[0, 1]`, is at most the convex combination of the distances of the end points. In
a space of nonpositive curvature every point has a ball that is a convex region
(`CurvatureLE.exists_isConvexRegion`). The results of this file use only this property.

A map `γ` on `[0, T]` with `d(γ u, γ v) = ℓ |u - v|` for `|u - v| ≤ h` (`IsWindowGeodesic h ℓ γ T`)
is a geodesic of constant speed `ℓ`.

* `IsWindowGeodesic.dist_le`: the distance between two geodesics that are close to each other is a
  convex function.
* `IsWindowGeodesic.of_mapsTo`: a geodesic in a convex region is a shortest path.
* `IsWindowGeodesic.exists_near`: in a complete space there is, for every point `q` close to the end
  point of a geodesic `γ`, a geodesic from `γ 0` to `q` close to `γ`.

These are Lemmas 9.2.3 and 9.2.4 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001). There the existence is proved in locally compact spaces. The proof here uses the contraction
principle instead of compactness. The theorem of Cartan and Hadamard without local compactness is due
to S. Alexander and R. Bishop, *The Hadamard–Cartan theorem in locally convex metric spaces* (1990).
-/

@[expose] public section

open Real Set Filter TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

variable {X : Type*} [MetricSpace X] {U V : Set X}

/-- A **convex region**: a set `U` whose points are joined by geodesic segments of `X`, which lie in
`U`, such that the distance of two segments with end points in `U` is at most the convex combination
of the distances of the end points. -/
structure IsConvexRegion (U : Set X) : Prop where
  exists_isGeodesicSegment : ∀ x ∈ U, ∀ y ∈ U, ∃ γ : ℝ → X, IsGeodesicSegment γ x y
  mem_of_between : ∀ x ∈ U, ∀ y ∈ U, ∀ m, dist x m + dist m y = dist x y → m ∈ U
  dist_le : ∀ a ∈ U, ∀ b ∈ U, ∀ a' ∈ U, ∀ b' ∈ U, ∀ σ τ : ℝ → X, IsGeodesicSegment σ a b →
    IsGeodesicSegment τ a' b' → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (σ t) (τ t) ≤ (1 - t) * dist a a' + t * dist b b'

theorem IsConvexRegion.eqOn (hU : IsConvexRegion U) {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    {σ τ : ℝ → X}
    (hσ : IsGeodesicSegment σ a b) (hτ : IsGeodesicSegment τ a b) : EqOn σ τ (Icc 0 1) :=
    fun t ht => by
  have := hU.dist_le a ha b hb a ha b hb σ τ hσ hτ t ht
  rw [dist_self, dist_self, mul_zero, mul_zero, add_zero] at this
  exact dist_le_zero.1 this

private theorem exists_segment_subtype {x y : X} (hx : x ∈ U) (hy : y ∈ U) {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y)
    (hU : MapsTo γ (Icc 0 1) U) : ∃ γ' : ℝ → U, IsGeodesicSegment γ' ⟨x, hx⟩ ⟨y, hy⟩ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (γ' t : X) = γ t := by
  classical
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨x, hx⟩ : U) : X) = γ t := by
    rw [dite_eq_left (hU ht)]
  refine ⟨fun t => if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨x, hx⟩,
    ⟨Subtype.ext ?_, Subtype.ext ?_, fun s hs t ht => ?_⟩, h⟩
  · rw [h 0 (left_mem_Icc.2 zero_le_one), hγ.source]
  · rw [h 1 (right_mem_Icc.2 zero_le_one), hγ.target]
  · rw [Subtype.dist_eq, h s hs, h t ht, hγ.dist_eq s hs t ht, Subtype.dist_eq]

/-- **In a space of nonpositive curvature small balls are convex regions.** -/
theorem CurvatureLE.exists_isConvexRegion {κ : ℝ} [CurvatureLE κ X] (hκ : κ ≤ 0) (p : X) :
    ∃ r > 0, IsConvexRegion (Metric.ball p r) := by
  have : CurvatureLE 0 X := CurvatureLE.mono_curvature (κ := κ) hκ
  obtain ⟨r, hr, hU⟩ := CurvatureLE.exists_ball (κ := 0) p
  have hp : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  have zero {t : ℝ} {c : ℝ} (hc : 0 < c) : √0 * t < c := by rwa [sqrt_zero, zero_mul]
  have hseg : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, ∃ γ : ℝ → X, IsGeodesicSegment γ x y :=
    fun x hx y hy => hU.exists_isGeodesicSegment hx hy (zero pi_pos)
  have hmem : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, ∀ m, dist x m + dist m y = dist x y →
      m ∈ Metric.ball p r := fun x hx y hy m hm => by
    have := hU.dist_le_of_between hx hy hp hm (le_max_left (dist p x) (dist p y)) (le_max_right _ _)
      (zero (by positivity)).le (zero (by positivity))
    rw [Metric.mem_ball'] at hx hy ⊢
    exact this.trans_lt (max_lt hx hy)
  have hmaps {x y : X} (hx : x ∈ Metric.ball p r) (hy : y ∈ Metric.ball p r) {γ : ℝ → X}
      (hγ : IsGeodesicSegment γ x y) : MapsTo γ (Icc 0 1) (Metric.ball p r) := fun t ht =>
    hmem x hx y hy _ (hγ.dist_add_dist ht)
  have hcat : IsCATSpace 0 (Metric.ball p r) := by
    refine ⟨⟨fun {x y} _ _ _ => ?_, fun {x y z m} _ _ _ hm h => hU.dist_le x.2 y.2 z.2 hm h⟩⟩
    obtain ⟨γ, hγ⟩ := hseg x x.2 y y.2
    obtain ⟨γ', h', -⟩ := exists_segment_subtype x.2 y.2 hγ (hmaps x.2 y.2 hγ)
    exact ⟨γ', h'⟩
  have : IsCATZeroSpace (Metric.ball p r) := isCATSpace_zero_iff.1 hcat
  refine ⟨r, hr, hseg, hmem, fun a ha b hb a' ha' b' hb' σ τ hσ hτ t ht => ?_⟩
  obtain ⟨σ', h₁, e₁⟩ := exists_segment_subtype ha hb hσ (hmaps ha hb hσ)
  obtain ⟨τ', h₂, e₂⟩ := exists_segment_subtype ha' hb' hτ (hmaps ha' hb' hτ)
  rw [← e₁ t ht, ← e₂ t ht]
  exact dist_apply_apply_le h₁ h₂ ht

/-! ### A maximum principle -/

/-- A continuous function on `[0, T]` that at every interior point is at most the mean of its values
at two symmetric points lies below its chord. -/
theorem le_chord_of_forall_exists_midpoint {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T))
    (h : ∀ t ∈ Ioo 0 T, ∃ δ > 0, δ ≤ t ∧ t + δ ≤ T ∧ f t ≤ (f (t - δ) + f (t + δ)) / 2) {t : ℝ}
    (ht : t ∈ Icc 0 T) : f t ≤ (1 - t / T) * f 0 + t / T * f T := by
  set g : ℝ → ℝ := fun t => f t - ((1 - t / T) * f 0 + t / T * f T) with hg
  have hgc : ContinuousOn g (Icc 0 T) := hf.sub (by fun_prop)
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le) hgc
  suffices hle : g u ≤ 0 by
    have h1 : g t ≤ 0 := (hmax ht : g t ≤ g u).trans hle
    simp only [hg] at h1
    linarith
  by_contra! hpos
  -- the first maximum
  have hZ : IsCompact (Icc 0 T ∩ g ⁻¹' {g u}) :=
    isCompact_Icc.of_isClosed_subset (hgc.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton)
      inter_subset_left
  obtain ⟨v, ⟨hv, hgv⟩, hmin⟩ := hZ.exists_isLeast ⟨u, hu, rfl⟩
  have hgv : g v = g u := hgv
  have g0 : g 0 = 0 := by simp [hg]
  have gT : g T = 0 := by simp [hg, hT.ne']
  have hv0 : 0 < v := hv.1.lt_of_ne fun e => by rw [← e, g0] at hgv; linarith
  have hvT : v < T := hv.2.lt_of_ne fun e => by rw [e, gT] at hgv; linarith
  obtain ⟨δ, hδ, h1, h2, h3⟩ := h v ⟨hv0, hvT⟩
  have m1 : v - δ ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have m2 : v + δ ∈ Icc 0 T := ⟨by linarith, h2⟩
  have k1 : g (v - δ) < g u := lt_of_le_of_ne (hmax m1) fun e => by linarith [hmin ⟨m1, e⟩]
  have k2 : g (v + δ) ≤ g u := hmax m2
  have k3 : g v ≤ (g (v - δ) + g (v + δ)) / 2 := by
    simp only [hg]
    have : (1 - v / T) * f 0 + v / T * f T = (((1 - (v - δ) / T) * f 0 + (v - δ) / T * f T) +
        ((1 - (v + δ) / T) * f 0 + (v + δ) / T * f T)) / 2 := by ring
    linarith
  linarith

/-! ### Geodesics of constant speed -/

/-- A **geodesic of constant speed** `ℓ` on `[0, T]`, which is a shortest path on intervals of
length at most `h`. -/
def IsWindowGeodesic (h ℓ : ℝ) (γ : ℝ → X) (T : ℝ) : Prop :=
  ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, |u - v| ≤ h → dist (γ u) (γ v) = ℓ * |u - v|

namespace IsWindowGeodesic

variable {h h' ℓ ℓ' T : ℝ} {γ α β : ℝ → X}

theorem mono (hγ : IsWindowGeodesic h ℓ γ T) (hh : h' ≤ h) : IsWindowGeodesic h' ℓ γ T :=
  fun u hu v hv huv => hγ u hu v hv (huv.trans hh)

theorem continuousOn (hγ : IsWindowGeodesic h ℓ γ T) (hh : 0 < h) : ContinuousOn γ (Icc 0 T) := by
  intro t ht
  have h1 : Tendsto (fun u => ℓ * |u - t|) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have : Continuous fun u : ℝ => ℓ * |u - t| := by fun_prop
    simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (h1.congr' ?_)
  have h2 : ∀ᶠ u in 𝓝 t, |u - t| < h := Metric.ball_mem_nhds t hh
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with u hu h3
  exact (hγ u hu t ht h3.le).symm

/-- A short piece of a geodesic is a geodesic segment. -/
theorem isGeodesicSegment (hγ : IsWindowGeodesic h ℓ γ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T)
    (hh : b - a ≤ h) : IsGeodesicSegment (fun s => γ (a + s * (b - a))) (γ a) (γ b) := by
  have hm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : a + s * (b - a) ∈ Icc 0 T :=
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine ⟨by simp, by simp, fun s hs t ht => ?_⟩
  have e : a + s * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) := by ring
  have hst : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rw [hγ _ (hm hs) _ (hm ht), hγ a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩, e, abs_mul,
    abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.2 hab)]
  · ring
  · rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  · rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 hab)]
    nlinarith

/-- A geodesic segment, parametrized on `[0, T]`. -/
theorem of_isGeodesicSegment {σ : ℝ → X} {x y : X} (hσ : IsGeodesicSegment σ x y) (hT : 0 < T)
    (h : ℝ) :
    IsWindowGeodesic h (dist x y / T) (fun t => σ (t / T)) T := fun u hu v hv _ => by
  have hm {u : ℝ} (hu : u ∈ Icc 0 T) : u / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu.1 hT.le, (div_le_one hT).2 hu.2⟩
  rw [hσ.dist_eq _ (hm hu) _ (hm hv), ← sub_div, abs_div, abs_of_pos hT]
  ring

/-- **The distance between two geodesics that are close to each other is convex** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 9.2.3). It is enough that for every
`t` the points `α t` and `β t` lie in a common open convex region. -/
theorem dist_le (hα : IsWindowGeodesic h ℓ α T) (hβ : IsWindowGeodesic h' ℓ' β T) (hh : 0 < h)
    (hh' : 0 < h')
    (hT : 0 < T) (hU : ∀ t ∈ Icc 0 T, ∃ U : Set X, IsOpen U ∧ IsConvexRegion U ∧ α t ∈ U ∧ β t ∈ U)
    {t : ℝ}
    (ht : t ∈ Icc 0 T) : dist (α t) (β t) ≤ (1 - t / T) * dist (α 0) (β 0) + t / T *
    dist (α T) (β T) := by
  have cα := hα.continuousOn hh
  have cβ := hβ.continuousOn hh'
  refine le_chord_of_forall_exists_midpoint (f := fun t => dist (α t) (β t)) hT
    (continuous_dist.comp_continuousOn (cα.prodMk cβ))
    (fun t ht => ?_) ht
  obtain ⟨U, hUo, hU, h1, h2⟩ := hU t (Ioo_subset_Icc_self ht)
  have hn : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have ev : ∀ᶠ s in 𝓝 t, α s ∈ U ∧ β s ∈ U :=
    ((cα.continuousAt hn).eventually (hUo.mem_nhds h1)).and
    ((cβ.continuousAt hn).eventually (hUo.mem_nhds h2))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ev
  set δ := min (min (r / 2) (min t (T - t))) (min (h / 2) (h' / 2)) with hδ
  have ht0 := ht.1
  have htT := sub_pos.2 ht.2
  have hδ0 : 0 < δ := by positivity
  have d1 : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ t := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : δ ≤ T - t := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have d4 : δ ≤ h / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d5 : δ ≤ h' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ0, d2, by linarith, ?_⟩
  have m1 := hball (y := t - δ) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]; linarith)
  have m2 := hball (y := t + δ) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]; linarith)
  have s1 := hα.isGeodesicSegment (a := t - δ) (b := t + δ) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have s2 := hβ.isGeodesicSegment (a := t - δ) (b := t + δ) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have := hU.dist_le _ m1.1 _ m2.1 _ m1.2 _ m2.2 _ _ s1 s2 (1 / 2) ⟨by norm_num, by norm_num⟩
  have e : t - δ + 1 / 2 * (t + δ - (t - δ)) = t := by ring
  rw [e] at this
  linarith

/-- **A geodesic in an open convex region is a shortest path.** -/
theorem of_mapsTo (hα : IsWindowGeodesic h ℓ α T) (hh : 0 < h) (hT : 0 < T) (hUo : IsOpen U)
    (hU : IsConvexRegion U) (hm : MapsTo α (Icc 0 T) U) : IsWindowGeodesic T ℓ α T := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h1 : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  obtain ⟨σ, hσ⟩ := hU.exists_isGeodesicSegment _ (hm h0) _ (hm h1)
  have hβ := of_isGeodesicSegment hσ hT T
  have key : EqOn α (fun t => σ (t / T)) (Icc 0 T) := fun t ht => by
    have := hα.dist_le hβ hh hT hT (fun t ht =>
      ⟨U, hUo, hU, hm ht, hU.mem_of_between _ (hm h0) _ (hm h1) _
      (hσ.dist_add_dist ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩)⟩) ht
    simp only [zero_div, div_self hT.ne', hσ.source, hσ.target, dist_self, mul_zero,
      add_zero] at this
    exact dist_le_zero.1 this
  -- the speeds agree
  have hs : ℓ = dist (α 0) (α T) / T := by
    have hu : min h T ∈ Icc 0 T := ⟨by positivity, min_le_right _ _⟩
    have e1 := hα 0 h0 _ hu (by rw [zero_sub, abs_neg, abs_of_nonneg hu.1]; exact min_le_left _ _)
    have e2 := hβ 0 h0 _ hu (by rw [zero_sub, abs_neg, abs_of_nonneg hu.1]; exact hu.2)
    rw [key h0, key hu, e2] at e1
    refine (mul_right_cancel₀ ?_ e1).symm
    rw [zero_sub, abs_neg, abs_of_nonneg hu.1]
    positivity
  intro u hu v hv huv
  rw [key hu, key hv, hs]
  exact hβ u hu v hv huv

/-- The point `x` is the midpoint of the segment from `y` to `q`, and `α` reaches `x` from `y` in
the time `η`: then `α` is continued by the segment. -/
private theorem extend {η r : ℝ} (hη : 0 < η) (hηT : η ≤ T) (hα : IsWindowGeodesic η ℓ α T)
    (hU : IsConvexRegion U)
    {σ : ℝ → X} {q : X} (hσ : IsGeodesicSegment σ (α (T - η)) q) (hx : σ (1 / 2) = α T)
    (h1 : α (T - η) ∈ U)
    (h2 : α T ∈ U) (hγ : ∀ t ∈ Icc 0 T, dist (α t) (γ t) ≤ r)
    (hσγ : ∀ s ∈ Icc (0 : ℝ) 1, dist (σ s) (γ (T - η + s * (T + η - (T - η)))) ≤ r) :
    ∃ α' : ℝ → X, IsWindowGeodesic η ℓ α' (T + η) ∧ α' 0 = α 0 ∧ α' (T + η) = q ∧
      ∀ t ∈ Icc 0 (T + η), dist (α' t) (γ t) ≤ r := by
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hT : 0 < T := hη.trans_le hηT
  have dy : dist (α (T - η)) (α T) = dist (α (T - η)) q / 2 := by
    rw [← hx, hσ.dist_source_apply half]; ring
  have dy' : dist (α (T - η)) (α T) = ℓ * η := by
    rw [hα _ ⟨by linarith, by linarith⟩ _ ⟨hT.le, le_rfl⟩
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]),
      sub_sub_cancel_left, abs_neg, abs_of_pos hη]
  set β : ℝ → X := fun t => σ ((t - (T - η)) / (2 * η)) with hβ
  have hm {t : ℝ} (ht : t ∈ Icc (T - η) (T + η)) : (t - (T - η)) / (2 * η) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht.1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [ht.2])⟩
  have hβd {u v : ℝ} (hu : u ∈ Icc (T - η) (T + η)) (hv : v ∈ Icc (T - η) (T + η)) :
      dist (β u) (β v) = ℓ * |u - v| := by
    rw [hβ, hσ.dist_eq _ (hm hu) _ (hm hv), ← sub_div, sub_sub_sub_cancel_right, abs_div,
      abs_of_pos (by positivity : 0 < 2 * η), show dist (α (T - η)) q = 2 * (ℓ * η) by linarith]
    field_simp
  -- the two curves agree on `[T - η, T]`
  have hagree {t : ℝ} (ht : t ∈ Icc (T - η) T) : α t = β t := by
    have s1 := hα.isGeodesicSegment (a := T - η) (b := T) (by linarith) (by linarith) le_rfl
      (by linarith)
    have s2 : IsGeodesicSegment (fun s => σ (s / 2)) (α (T - η)) (α T) := by
      have hm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨by simp [hσ.source], hx, fun s hs t ht => ?_⟩
      rw [hσ.dist_eq _ (hm hs) _ (hm ht), dy, ← sub_div, abs_div, abs_two]
      ring
    have := hU.eqOn h1 h2 s1 s2 (x := (t - (T - η)) / η)
      ⟨div_nonneg (by linarith [ht.1]) hη.le, (div_le_one hη).2 (by linarith [ht.2])⟩
    simp only [sub_sub_cancel, div_mul_cancel₀ _ hη.ne', add_sub_cancel] at this
    rw [this, hβ]
    congr 1
    rw [div_div, mul_comm]
  set A : ℝ → X := fun t => if t ≤ T then α t else β t with hA
  have a1 {t : ℝ} (ht : t ≤ T) : A t = α t := ite_eq_left ht
  have a2 {t : ℝ} (ht : T - η ≤ t) : A t = β t := by
    by_cases h : t ≤ T
    · rw [a1 h, hagree ⟨ht, h⟩]
    · exact ite_eq_right h
  refine ⟨A, fun u hu v hv huv => ?_, a1 hT.le, ?_, fun t ht => ?_⟩
  · have hle := abs_le.1 huv
    rcases le_total u T with h | h <;> rcases le_total v T with h' | h'
    · rw [a1 h, a1 h', hα u ⟨hu.1, h⟩ v ⟨hv.1, h'⟩ huv]
    · rw [a2 (t := u) (by linarith), a2 (t := v) (by linarith),
        hβd ⟨by linarith, hu.2⟩ ⟨by linarith, hv.2⟩]
    · rw [a2 (t := u) (by linarith), a2 (t := v) (by linarith),
        hβd ⟨by linarith, hu.2⟩ ⟨by linarith, hv.2⟩]
    · rw [a2 (t := u) (by linarith), a2 (t := v) (by linarith),
        hβd ⟨by linarith, hu.2⟩ ⟨by linarith, hv.2⟩]
  · rw [a2 (by linarith), hβ]
    have : (T + η - (T - η)) / (2 * η) = 1 := by rw [div_eq_one_iff_eq (by positivity)]; ring
    simp only [this, hσ.target]
  · rcases le_total t T with h | h
    · rw [a1 h]; exact hγ t ⟨ht.1, h⟩
    · rw [a2 (by linarith)]
      have := hσγ _ (hm (t := t) ⟨by linarith, ht.2⟩)
      have e : T - η + (t - (T - η)) / (2 * η) * (T + η - (T - η)) = t := by
        have : T + η - (T - η) = 2 * η := by ring
        rw [this, div_mul_cancel₀ _ (by positivity), add_sub_cancel]
      rwa [e] at this

/-- **Geodesics near a given geodesic** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 9.2.4, for complete spaces). Let `X` be complete, and let every point have a
ball that is a convex region. For a geodesic `γ` on `[0, 1]` there is `ρ > 0` such that the balls of
radius `ρ` about the points of `γ` lie in open convex regions, and every point at distance at most
`ρ / 8` from `γ 1` is the end point of a geodesic from `γ 0` that stays at distance at most `ρ / 8`
from `γ`. -/
theorem exists_near [CompleteSpace X] (hloc : ∀ p : X, ∃ r > 0, IsConvexRegion (Metric.ball p r))
    (hγ : IsWindowGeodesic h ℓ γ 1) (hh : 0 < h) :
    ∃ ρ > 0, (∀ t ∈ Icc (0 : ℝ) 1, ∃ U : Set X, IsOpen U ∧ IsConvexRegion U ∧
    Metric.ball (γ t) ρ ⊆ U) ∧
      ∃ η > 0, ∀ q, dist q (γ 1) ≤ ρ / 8 → ∃ (α : ℝ → X) (ℓ' : ℝ), IsWindowGeodesic η ℓ' α 1 ∧ α 0 =
      γ 0 ∧
        α 1 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist (α t) (γ t) ≤ ρ / 8 := by
  choose R hR hreg using hloc
  obtain ⟨ρ, hρ, hleb⟩ := lebesgue_number_lemma_of_metric (s := γ '' Icc 0 1)
    (c := fun p => Metric.ball p (R p))
    (isCompact_Icc.image_of_continuousOn (hγ.continuousOn hh)) (fun p => Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hR x)⟩
  have hreg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ U :
    Set X, IsOpen U ∧ IsConvexRegion U ∧ Metric.ball (γ t) ρ ⊆ U := by
    obtain ⟨p, hp⟩ := hleb _ (mem_image_of_mem γ ht)
    exact ⟨_, Metric.isOpen_ball, hreg p, hp⟩
  refine ⟨ρ, hρ, hreg', ?_⟩
  -- the length of the steps
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / h) (4 * |ℓ| / ρ))
  have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) ≤ 2 / h).trans_lt
    ((le_max_left _ _).trans_lt hn)
  set η : ℝ := 1 / n with hηn
  have hη : 0 < η := by positivity
  have hη2 : 2 * η ≤ h := by
    have := (div_lt_iff₀ hh).1 ((le_max_left _ _).trans_lt hn)
    rw [hηn, mul_one_div, div_le_iff₀ hn0]; linarith
  have hηℓ : |ℓ| * η < ρ / 4 := by
    have := (div_lt_iff₀ hρ).1 ((le_max_right _ _).trans_lt hn)
    rw [hηn, mul_one_div, div_lt_iff₀ hn0]; linarith
  have hηγ {t : ℝ} (h0 : 0 ≤ t) (h1 : t + η ≤ 1) : dist (γ t) (γ (t + η)) < ρ / 4 := by
    rw [hγ t ⟨h0, by linarith⟩ _ ⟨by linarith, h1⟩
      (by rw [sub_add_cancel_left, abs_neg, abs_of_pos hη]; linarith),
      sub_add_cancel_left, abs_neg, abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_right (le_abs_self ℓ) hη.le).trans_lt hηℓ
  refine ⟨η, hη, ?_⟩
  suffices H : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ q, dist q (γ (k * η)) ≤ ρ / 8 → ∃ (α : ℝ → X) (ℓ' : ℝ),
      IsWindowGeodesic η ℓ' α (k * η) ∧ α 0 = γ 0 ∧ α (k * η) = q ∧ ∀ t ∈ Icc 0 (k * η),
      dist (α t) (γ t) ≤ ρ / 8 by
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    have := H n hn1 le_rfl
    rwa [hηn, mul_one_div, div_self hn0.ne'] at this
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hk1 q hq
    rw [Nat.cast_one, one_mul] at hq ⊢
    have hη1 : η ≤ 1 := by rw [hηn, div_le_one hn0]; exact_mod_cast hk1
    obtain ⟨U, -, hU, hUb⟩ := hreg' 0 ⟨le_rfl, zero_le_one⟩
    have h0 := hUb (Metric.mem_ball_self hρ)
    have h1 := hηγ le_rfl (by linarith : 0 + η ≤ 1)
    rw [zero_add] at h1
    have hγη : γ η ∈ U := hUb (by rw [Metric.mem_ball']; linarith)
    have hqU : q ∈ U := hUb (by
      rw [Metric.mem_ball]; linarith [dist_triangle q (γ η) (γ 0), dist_comm (γ 0) (γ η)])
    obtain ⟨σ, hσ⟩ := hU.exists_isGeodesicSegment _ h0 _ hqU
    refine ⟨fun t => σ (t / η), _, of_isGeodesicSegment hσ hη η, by simp [hσ.source],
      by simp [hη.ne', hσ.target], fun t ht => ?_⟩
    have s1 := hγ.isGeodesicSegment (a := 0) (b := η) le_rfl hη.le hη1 (by linarith)
    have ht' : t / η ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hη.le, (div_le_one hη).2 ht.2⟩
    have := hU.dist_le _ h0 _ hqU _ h0 _ hγη _ _ hσ s1 _ ht'
    simp only [sub_zero, zero_add, div_mul_cancel₀ _ hη.ne', dist_self, mul_zero] at this
    exact this.trans ((mul_le_of_le_one_left dist_nonneg ht'.2).trans hq)
  | succ k hk ih =>
    intro hk1 q hq
    set T : ℝ := k * η with hT
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hηT : η ≤ T := by nlinarith
    have hT0 : 0 < T := hη.trans_le hηT
    have eT : ((k + 1 : ℕ) : ℝ) * η = T + η := by push_cast; ring
    have hT1 : T + η ≤ 1 := by
      rw [← eT, hηn, mul_one_div, div_le_one hn0]; exact_mod_cast hk1
    rw [eT] at hq ⊢
    obtain ⟨U, -, hU, hUb⟩ := hreg' T ⟨hT0.le, by linarith⟩
    have g1 := hηγ (t := T - η) (by linarith) (by linarith)
    rw [sub_add_cancel] at g1
    have g2 := hηγ hT0.le hT1
    have hγ1 : γ (T - η) ∈ U := hUb (by rw [Metric.mem_ball]; linarith)
    have hγ2 : γ (T + η) ∈ U := hUb (by rw [Metric.mem_ball']; linarith)
    have hqU : q ∈ U := hUb (by
      rw [Metric.mem_ball]; linarith [dist_triangle q (γ (T + η)) (γ T),
        dist_comm (γ T) (γ (T + η))])
    have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hTm : T - η ∈ Icc 0 T := ⟨by linarith, by linarith⟩
    let B := Metric.closedBall (γ T) (ρ / 8)
    choose α ℓ' h1 h2 h3 h4 using fun x : B => ih (by lia) x x.2
    have hyU (x : B) : α x (T - η) ∈ U := hUb (by
      rw [Metric.mem_ball]; linarith [dist_triangle (α x (T - η)) (γ (T - η)) (γ T), h4 x _ hTm])
    choose σ hσ using fun x : B => hU.exists_isGeodesicSegment _ (hyU x) _ hqU
    have sγ := hγ.isGeodesicSegment (a := T - η) (b := T + η) (by linarith) (by linarith) hT1
      (by linarith)
    have hσγ (x : B) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        dist (σ x s) (γ (T - η + s * (T + η - (T - η)))) ≤ ρ / 8 := by
      have := hU.dist_le _ (hyU x) _ hqU _ hγ1 _ hγ2 _ _ (hσ x) sγ s hs
      have k1 := mul_le_mul_of_nonneg_left (h4 x _ hTm) (sub_nonneg.2 hs.2)
      have k2 := mul_le_mul_of_nonneg_left hq hs.1
      linarith
    -- the midpoint map is a contraction
    let Φ : B → B := fun x => ⟨σ x (1 / 2), by
      have := hσγ x _ half
      rwa [show T - η + 1 / 2 * (T + η - (T - η)) = T by ring] at this⟩
    have hΦ : ContractingWith (1 / 2) Φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
      have k1 := hU.dist_le _ (hyU x) _ hqU _ (hyU x') _ hqU _ _ (hσ x) (hσ x') _ half
      have k2 := (h1 x).dist_le (h1 x') hη hη hT0 (fun t ht => by
        obtain ⟨V, hVo, hV, hVb⟩ := hreg' t ⟨ht.1, by linarith [ht.2]⟩
        exact ⟨V, hVo, hV, hVb (by rw [Metric.mem_ball]; linarith [h4 x t ht]),
          hVb (by rw [Metric.mem_ball]; linarith [h4 x' t ht])⟩) hTm
      rw [h2, h2, dist_self, mul_zero, zero_add, h3, h3] at k2
      have k3 : (T - η) / T * dist (x : X) x' ≤ dist (x : X) x' :=
        mul_le_of_le_one_left dist_nonneg ((div_le_one hT0).2 hTm.2)
      rw [dist_self] at k1
      change dist (σ x (1 / 2)) (σ x' (1 / 2)) ≤ ((1 / 2 : NNReal) : ℝ) * dist (x : X) x'
      push_cast
      linarith
    have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
    have : Nonempty B := ⟨⟨γ T, Metric.mem_closedBall_self (by positivity)⟩⟩
    obtain ⟨x, hx⟩ : ∃ x, Φ x = x := ⟨_, hΦ.fixedPoint_isFixedPt⟩
    have hx : σ x (1 / 2) = x := congrArg Subtype.val hx
    obtain ⟨α', a1, a2, a3, a4⟩ := extend hη hηT (h1 x) hU (hσ x) (hx.trans (h3 x).symm) (hyU x)
      (by rw [h3 x]; exact hUb (by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.1 x.2]))
      (h4 x) (hσγ x)
    exact ⟨α', _, a1, a2.trans (h2 x), a3, a4⟩

end IsWindowGeodesic

end TopComb.LengthSpaces
