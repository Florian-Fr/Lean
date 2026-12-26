module

public import TopComb.LengthSpaces.AngleBounds
public import TopComb.NormalBalls.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Tactic.LinearCombination

/-!
# Shortest paths in normal regions

Let `U` be a normal region of a metric space for the curvature bound `κ`, for instance a normal
ball.

* `IsNormalRegion.existsUnique_geodesicSegment`: two points of `U` are joined by exactly one
  shortest path, and this path is contained in `U`.
* `IsCATOn.tendsto_of_tendsto_dist`: a point is close to the point `m` between `x` and `y` if its
  distances to `x` and `y` are close to those of `m`. It follows that shortest paths depend
  continuously on both end points (`IsNormalRegion.continuousOn_geodesicSegment`). Neither
  completeness nor local compactness is assumed.
* `IsNormalRegion.isShortestOn_of_isLocalGeodesicOn`: geodesics contained in `U` are shortest paths.
  There is no condition on their length: it is always less than `π / √κ`.
* `IsNormalRegion.isShortestOn_of_upperAngle_eq_pi`: two shortest paths in `U` that form the angle
  `π` form a shortest path.
* `IsNormalRegion.contractibleSpace`: normal regions are contractible. Hence spaces of curvature
  bounded above are strongly locally contractible
  (`CurvatureBoundedAbove.stronglyLocallyContractibleSpace`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Proposition 9.1.17 and Remark 9.1.18.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.NormalBalls

variable {X : Type*} [MetricSpace X] {κ : ℝ} {U : Set X} {p x y m : X}

/-! ### Uniqueness -/

/-- **Uniqueness of shortest paths** in a normal region. -/
theorem IsNormalRegion.eqOn (hU : IsNormalRegion κ U) (hx : x ∈ U) (hy : y ∈ U) {γ σ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) (hσ : IsGeodesicSegment σ x y) : EqOn γ σ (Icc 0 1) := by
  intro t ht
  refine (dist_eq_zero.1 (hU.isCATOn.dist_eq_zero_of_between hx hy (hU.mapsTo hx hy hσ ht)
    (hU.sqrt_mul_dist_lt hx hy) (hγ.dist_add_dist ht) (hσ.dist_add_dist ht) ?_)).symm
  rw [hγ.dist_source_apply ht, hσ.dist_source_apply ht]

/-- A point between two points of a normal region is determined by its distance from one of
them. -/
theorem IsNormalRegion.eq_of_between (hU : IsNormalRegion κ U) (hx : x ∈ U) (hy : y ∈ U) {m' : X}
    (h : dist x m + dist m y = dist x y) (h' : dist x m' + dist m' y = dist x y)
    (e : dist x m = dist x m') : m = m' :=
  (dist_eq_zero.1 (hU.isCATOn.dist_eq_zero_of_between hx hy (hU.isGeodConvex hx hy h')
    (hU.sqrt_mul_dist_lt hx hy) h h' e)).symm

/-- **Two points of a normal region are joined by exactly one shortest path**, up to the values
outside `[0, 1]`, and this path is contained in the region (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 9.1.17 (1)). -/
theorem IsNormalRegion.existsUnique_geodesicSegment (hU : IsNormalRegion κ U) (hx : x ∈ U)
    (hy : y ∈ U) : ∃ γ : ℝ → X, IsGeodesicSegment γ x y ∧ MapsTo γ (Icc 0 1) U ∧
      ∀ σ : ℝ → X, IsGeodesicSegment σ x y → EqOn σ γ (Icc 0 1) := by
  obtain ⟨γ, hγ⟩ := hU.exists_isGeodesicSegment hx hy
  exact ⟨γ, hγ, hU.mapsTo hx hy hγ, fun σ hσ => hU.eqOn hx hy hσ hγ⟩

/-! ### Continuity -/

/-- If `hav κ (d i)` tends to `0` and the numbers `d i` are in `[0, π / √κ]`, then `d i` tends to
`0`. -/
theorem tendsto_zero_of_tendsto_hav {ι : Type*} {l : Filter ι} {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i)
    (hπ : ∀ᶠ i in l, √κ * d i ≤ π) (h : Tendsto (fun i => hav κ (d i)) l (𝓝 0)) :
    Tendsto d l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (h0 i), fun ε hε => ?_⟩
  by_cases hb : √κ * ε ≤ π
  · filter_upwards [hπ, (tendsto_order.1 h).2 _ (hav_pos hε hb)] with i hi hi'
    by_contra hc
    exact (hav_le_hav hε.le (not_lt.1 hc) hi).not_gt hi'
  · filter_upwards [hπ] with i hi
    exact lt_of_mul_lt_mul_left (hi.trans_lt (not_le.1 hb)) (sqrt_nonneg κ)

/-- **Points that nearly divide a shortest path.** Let `m` be a point between `x` and `y`. If the
distances of the points `m' i` to `x` and `y` tend to those of `m`, then `m' i` tends to `m`. No
completeness or compactness is needed. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.tendsto_of_tendsto_dist (h : IsCATOn κ U) (hx : x ∈ U)
    (hy : y ∈ U) (hd : √κ * dist x y < π) (hm : dist x m + dist m y = dist x y) {ι : Type*}
    {l : Filter ι} {m' : ι → X} (hU : ∀ᶠ i in l, m' i ∈ U)
    (h1 : Tendsto (fun i => dist (m' i) x) l (𝓝 (dist x m)))
    (h2 : Tendsto (fun i => dist (m' i) y) l (𝓝 (dist m y))) : Tendsto m' l (𝓝 m) := by
  rw [tendsto_iff_dist_tendsto_zero]
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · have e1 : dist x m = 0 := le_antisymm (by linarith [dist_nonneg (x := m) (y := y)]) dist_nonneg
    rw [e1] at h1
    rwa [← dist_eq_zero.1 e1]
  have hper : ∀ᶠ i in l, √κ * (dist x y + dist y (m' i) + dist (m' i) x) < 2 * π := by
    have : Tendsto (fun i => √κ * (dist x y + dist y (m' i) + dist (m' i) x)) l
        (𝓝 (√κ * (dist x y + dist m y + dist x m))) := by
      simp only [dist_comm y (m' _)]
      exact ((tendsto_const_nhds.add h2).add h1).const_mul _
    refine (tendsto_order.1 this).2 _ ?_
    rw [show dist x y + dist m y + dist x m = 2 * dist x y by linarith]
    linarith
  -- the bound given by the comparison tends to `0`
  let F : ℝ → ℝ → ℝ := fun a b => (curvatureSine κ (dist m y) * hav κ a +
    curvatureSine κ (dist x m) * hav κ b - 2 * (curvatureSine κ ((dist x m + dist m y) / 2) *
      curvatureSine κ (dist x m / 2) * curvatureSine κ (dist m y / 2))) /
        curvatureSine κ (dist x m + dist m y)
  have hs : 0 < curvatureSine κ (dist x m + dist m y) := by rw [hm]; exact sn_pos h0 hd
  have hF0 : F (dist x m) (dist m y) = 0 := by
    have ht : IsModelTriangle κ (dist x m) (dist x m + dist m y) (dist m y) :=
      ⟨by linarith [dist_nonneg (x := m) (y := y)], le_rfl,
        by linarith [dist_nonneg (x := x) (y := m)], by
          rw [hm, show dist x m + dist x y + dist m y = 2 * dist x y by linarith]; linarith⟩
    have := ht.stewart dist_nonneg dist_nonneg
    rw [ht.cevianDist_self, hav_zero_right, mul_zero] at this
    simp only [F, ← this, zero_div]
  have hFlim : Tendsto (fun i => F (dist (m' i) x) (dist (m' i) y)) l (𝓝 0) := by
    rw [← hF0]
    exact ((((((continuous_hav κ).tendsto _).comp h1).const_mul _).add
      (((continuous_hav κ).tendsto _).comp h2 |>.const_mul _)).sub_const _).div_const _
  have hle : ∀ᶠ i in l, √κ * dist (m' i) m ≤ π ∧
      hav κ (dist (m' i) m) ≤ F (dist (m' i) x) (dist (m' i) y) := by
    filter_upwards [hU, hper] with i hi hi'
    have h3 := h.dist_le hx hy hi hm hi'
    have h4 := isModelTriangle_dist_add hm hi'
    have h5 : √κ * dist (m' i) m ≤ π :=
      (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg κ)).trans (sqrt_mul_cevianDist_le κ _ _ _ _)
    refine ⟨h5, ?_⟩
    rw [le_cevianDist_iff_stewart h4 dist_nonneg dist_nonneg (by linarith) dist_nonneg h5] at h3
    rwa [le_div_iff₀' hs]
  refine tendsto_zero_of_tendsto_hav (κ := κ) (fun _ => dist_nonneg) (hle.mono fun _ h => h.1) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFlim
    (.of_forall fun _ => hav_nonneg _ _) (hle.mono fun _ h => h.2)

/-- **Shortest paths depend continuously on their end points and on the parameter** in a normal
region (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Proposition 9.1.17 (2)). -/
theorem IsNormalRegion.continuousOn_geodesicSegment (hU : IsNormalRegion κ U) {G : X → X → ℝ → X}
    (hG : ∀ x ∈ U, ∀ y ∈ U, IsGeodesicSegment (G x y) x y) :
    ContinuousOn (fun q : X × X × ℝ => G q.1 q.2.1 q.2.2) (U ×ˢ U ×ˢ Icc 0 1) := by
  rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
  have h1 : Tendsto (fun q : X × X × ℝ => q.1) (𝓝[U ×ˢ U ×ˢ Icc 0 1] (x, y, t)) (𝓝 x) :=
    continuous_fst.continuousWithinAt
  have h2 : Tendsto (fun q : X × X × ℝ => q.2.1) (𝓝[U ×ˢ U ×ˢ Icc 0 1] (x, y, t)) (𝓝 y) :=
    (continuous_fst.comp continuous_snd).continuousWithinAt
  have h3 : Tendsto (fun q : X × X × ℝ => q.2.2) (𝓝[U ×ˢ U ×ˢ Icc 0 1] (x, y, t)) (𝓝 t) :=
    (continuous_snd.comp continuous_snd).continuousWithinAt
  have hd := h1.dist h2
  -- the distances of `G x' y' t'` to `x` and to `x'` differ by at most `dist x x'`
  have key {f g : X × X × ℝ → X} {a : X} {L : ℝ} {l : Filter (X × X × ℝ)}
      (hg : Tendsto g l (𝓝 a)) (hf : Tendsto (fun q => dist (f q) (g q)) l (𝓝 L)) :
      Tendsto (fun q => dist (f q) a) l (𝓝 L) := by
    have h0 : Tendsto (fun q => dist (g q) a) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun q => dist (f q) (g q) - dist (g q) a)
      (h := fun q => dist (f q) (g q) + dist (g q) a) (by simpa using hf.sub h0)
      (by simpa using hf.add h0) (fun q => ?_) fun q => dist_triangle _ _ _
    simp only
    linarith [dist_triangle_right (f q) (g q) a, dist_comm a (g q)]
  have hmem : ∀ᶠ q : X × X × ℝ in 𝓝[U ×ˢ U ×ˢ Icc 0 1] (x, y, t),
      q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2 ∈ Icc (0 : ℝ) 1 := eventually_mem_nhdsWithin
  refine hU.isCATOn.tendsto_of_tendsto_dist hx hy (hU.sqrt_mul_dist_lt hx hy)
    ((hG x hx y hy).dist_add_dist ht) (hmem.mono fun q hq => ?_) (key h1 ?_) (key h2 ?_)
  · exact hU.mapsTo hq.1 hq.2.1 (hG _ hq.1 _ hq.2.1) hq.2.2
  · rw [(hG x hx y hy).dist_source_apply ht]
    refine (h3.mul hd).congr' (hmem.mono fun q hq => ?_)
    change _ = dist (G q.1 q.2.1 q.2.2) q.1
    rw [dist_comm (G _ _ _), (hG _ hq.1 _ hq.2.1).dist_source_apply hq.2.2]
  · rw [(hG x hx y hy).dist_apply_target ht]
    refine ((h3.const_sub 1).mul hd).congr' (hmem.mono fun q hq => ?_)
    change _ = dist (G q.1 q.2.1 q.2.2) q.2.1
    rw [(hG _ hq.1 _ hq.2.1).dist_apply_target hq.2.2]

/-- The point that divides the shortest path from `γ₁ s` to `γ₂ t` in a fixed ratio depends
continuously on `s` and `t`, for continuous curves in a normal region. -/
theorem IsNormalRegion.continuousOn_geodesicSegment_curves (hU : IsNormalRegion κ U)
    {G : X → X → ℝ → X} (hG : ∀ x ∈ U, ∀ y ∈ U, IsGeodesicSegment (G x y) x y) {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {S : Set A} {T : Set B} {γ₁ : A → X} {γ₂ : B → X}
    (h₁ : ContinuousOn γ₁ S) (h₂ : ContinuousOn γ₂ T) (m₁ : MapsTo γ₁ S U) (m₂ : MapsTo γ₂ T U) :
    ContinuousOn (fun q : A × B × ℝ => G (γ₁ q.1) (γ₂ q.2.1) q.2.2) (S ×ˢ T ×ˢ Icc 0 1) :=
  (hU.continuousOn_geodesicSegment hG).comp
    ((h₁.comp continuousOn_fst fun _ (h : _ ∈ S ×ˢ T ×ˢ Icc 0 1) => h.1).prodMk
      ((h₂.comp (continuous_fst.comp continuous_snd).continuousOn
        fun _ (h : _ ∈ S ×ˢ T ×ˢ Icc 0 1) => h.2.1).prodMk
        (continuous_snd.comp continuous_snd).continuousOn))
    fun _ h => ⟨m₁ h.1, m₂ h.2.1, h.2.2⟩

/-! ### Geodesics are shortest paths -/

/-- A curve in a subset is a geodesic of the subset if it is a geodesic of the space. -/
theorem IsLocalGeodesicOn.exists_subtype {γ : ℝ → X} {s : Set ℝ} (h : IsLocalGeodesicOn γ s)
    (hs : s.Nonempty) (hγ : MapsTo γ s U) :
    ∃ γ' : ℝ → U, IsLocalGeodesicOn γ' s ∧ ∀ t ∈ s, (γ' t : X) = γ t := by
  classical
  obtain ⟨t₀, ht₀⟩ := hs
  have e {t : ℝ} (ht : t ∈ s) :
      ((if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨γ t₀, hγ ht₀⟩ : U) : X) = γ t := by
    rw [dite_eq_left (hγ ht)]
  refine ⟨fun t => if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨γ t₀, hγ ht₀⟩, fun t ht => ?_, fun t => e⟩
  obtain ⟨ε, hε, h'⟩ := h t ht
  refine ⟨ε, hε, fun u hu v hv => ?_⟩
  rw [Subtype.dist_eq, e hu.1, e hv.1, h' u hu v hv]

/-- A geodesic on `[u, v]` becomes a geodesic on `[0, v - u]` by a shift of the parameter. -/
theorem IsLocalGeodesicOn.comp_add {γ : ℝ → X} {s : Set ℝ} (h : IsLocalGeodesicOn γ s) (u : ℝ)
    {t : Set ℝ} (ht : ∀ w ∈ t, w + u ∈ s) : IsLocalGeodesicOn (fun w => γ (w + u)) t := by
  intro w hw
  obtain ⟨ε, hε, h'⟩ := h _ (ht w hw)
  refine ⟨ε, hε, fun a ha b hb => ?_⟩
  have hb' {c : ℝ} (hc : c ∈ t ∩ ball w ε) : c + u ∈ s ∩ ball (w + u) ε :=
    ⟨ht c hc.1, by rw [mem_ball, dist_add_right]; exact hc.2⟩
  rw [h' _ (hb' ha) _ (hb' hb), add_sub_add_right_eq_sub]

/-- **Geodesics in a normal region are shortest paths** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Proposition 9.1.17 (5)). The set of parameters is an interval of any
kind. For `κ > 0` it follows that the length is less than `π / √κ`. -/
theorem IsNormalRegion.isShortestOn_of_isLocalGeodesicOn (hU : IsNormalRegion κ U) {γ : ℝ → X}
    {s : Set ℝ} (hs : s.OrdConnected) (hγ : IsLocalGeodesicOn γ s) (hm : MapsTo γ s U) :
    IsShortestOn γ s := by
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]
    exact this v hv u hu (le_of_not_ge huv)
  have hsub : ∀ w ∈ Icc 0 (v - u), w + u ∈ s := fun w hw =>
    hs.out hu hv ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h1 := IsLocalGeodesicOn.comp_add hγ u hsub
  obtain ⟨γ', h2, h3⟩ := IsLocalGeodesicOn.exists_subtype (U := U) h1
    ⟨0, le_rfl, by linarith⟩ fun w hw => hm (hsub w hw)
  have : IsCATSpace κ U := hU.isCATSpace
  -- the geodesic is shortest on every initial part of length less than `π / √κ`
  have key {d : ℝ} (hd : 0 ≤ d) (hd' : √κ * d < π) (hdL : d ≤ v - u) :
      dist (γ u) (γ (d + u)) = d := by
    have h4 := IsCATSpace.isShortestOn_of_isLocalGeodesicOn hd hd' (h2.mono (Icc_subset_Icc_right
      hdL)) 0 (left_mem_Icc.2 hd) d (right_mem_Icc.2 hd)
    rw [Subtype.dist_eq, h3 0 ⟨le_rfl, hd.trans hdL⟩, h3 d ⟨hd, hdL⟩, zero_sub, abs_neg,
      abs_of_nonneg hd, zero_add] at h4
    exact h4
  have hL : √κ * (v - u) < π := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨c, hcπ, hb⟩ := hU.exists_bound
    have hc0 : 0 ≤ c := by simpa using hb _ (hm hu) _ (hm hu)
    have hκ : 0 < √κ := (sqrt_nonneg κ).lt_of_ne' fun h0 => by
      rw [h0, zero_mul] at hc; exact pi_pos.not_ge hc
    have e : √κ * ((c + π) / 2 / √κ) = (c + π) / 2 := mul_div_cancel₀ _ hκ.ne'
    have hdL : (c + π) / 2 / √κ ≤ v - u := by
      rw [div_le_iff₀' hκ]; linarith
    have hd0 : 0 ≤ (c + π) / 2 / √κ := by positivity
    have h5 := key hd0 (by rw [e]; linarith) hdL
    have h6 := hb _ (hm hu) _ (hm (hsub _ ⟨hd0, hdL⟩))
    rw [h5, e] at h6
    linarith
  have := key (sub_nonneg.2 huv) hL le_rfl
  rwa [sub_add_cancel, ← abs_of_nonneg (sub_nonneg.2 huv), abs_sub_comm] at this

/-- A geodesic in a normal region has length less than `π / √κ`. -/
theorem IsNormalRegion.sqrt_mul_sub_lt (hU : IsNormalRegion κ U) {γ : ℝ → X}
    {s : Set ℝ} (hs : s.OrdConnected) (hγ : IsLocalGeodesicOn γ s) (hm : MapsTo γ s U) {u v : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) : √κ * |u - v| < π := by
  rw [← hU.isShortestOn_of_isLocalGeodesicOn hs hγ hm u hu v hv]
  exact hU.sqrt_mul_dist_lt (hm hu) (hm hv)

/-! ### The angle `π` -/

/-- **Two shortest paths that form the angle `π`** in a normal region form a shortest path
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 9.1.17 (4)). -/
theorem IsNormalRegion.isShortestOn_of_upperAngle_eq_pi (hU : IsNormalRegion κ U) {γ η : ℝ → X}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) (hγU : MapsTo γ (Icc 0 a) U)
    (hηU : MapsTo η (Icc 0 b) U) (hθ : upperAngle γ η = π) :
    IsShortestOn (fun t => if t ≤ 0 then γ (-t) else η t) (Icc (-a) b) := by
  classical
  set δ : ℝ → X := fun t => if t ≤ 0 then γ (-t) else η t with hδ
  have hδ1 {t : ℝ} (ht : t ≤ 0) : δ t = γ (-t) := by simp [hδ, ht]
  have hδ2 {t : ℝ} (ht : 0 ≤ t) : δ t = η t := by
    rcases ht.eq_or_lt with rfl | ht
    · simp [hδ, h0]
    · simp [hδ, ht.not_ge]
  -- near the common point the distances are those of a shortest path
  obtain ⟨c, hc, hca, hcb, hcπ⟩ : ∃ c > 0, c ≤ a ∧ c ≤ b ∧ √κ * (4 * c) < 2 * π := by
    refine ⟨min (min a b) (π / (4 * (√κ + 1))), by positivity, (min_le_left _ _).trans
      (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : (4 * min (min a b) (π / (4 * (√κ + 1)))) ≤ π / (√κ + 1) := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans (le_of_eq ?_)
      field_simp
    refine (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg κ)).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos, sqrt_nonneg κ]
  have near {s t : ℝ} (hs : 0 < s) (hsc : s ≤ c) (ht : 0 < t) (htc : t ≤ c) :
      dist (γ s) (η t) = s + t := by
    have hγs := hγ.mono (Icc_subset_Icc_right (hsc.trans hca))
    have hηt := hη.mono (Icc_subset_Icc_right (htc.trans hcb))
    have d1 : dist (γ s) (γ 0) = s := by rw [dist_comm]; exact hγs.dist_zero (right_mem_Icc.2 hs.le)
    have d2 : dist (η 0) (η t) = t := hηt.dist_zero (right_mem_Icc.2 ht.le)
    have hle : dist (γ s) (η t) ≤ s + t := by
      have := dist_triangle (γ s) (γ 0) (η t)
      rwa [d1, h0, d2] at this
    have hp : √κ * (s + dist (γ s) (η t) + t) < 2 * π :=
      (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt hcπ
    obtain ⟨θ, h1, h2⟩ := hU.isCATOn.exists_hasAngle hs ht hγs hηt h0
      (hγU.mono_left (Icc_subset_Icc_right (hsc.trans hca)))
      (hηU.mono_left (Icc_subset_Icc_right (htc.trans hcb))) hp
    rw [← h1.upperAngle_eq, hθ] at h2
    have h3 : IsModelTriangle κ s t (dist (γ s) (η t)) := by
      have e1 := dist_triangle_left (γ 0) (η t) (γ s)
      have e2 := dist_triangle (γ s) (γ 0) (η t)
      have e3 := dist_triangle_right (γ s) (γ 0) (η t)
      rw [d1, h0, d2] at e1 e2 e3
      refine ⟨by linarith, by linarith, hle, ?_⟩
      rwa [add_right_comm] at hp
    exact (compAngle_eq_pi_iff h3 hs ht).1 (le_antisymm (compAngle_le_pi _ _ _ _) h2)
  refine hU.isShortestOn_of_isLocalGeodesicOn ordConnected_Icc (fun t ht => ?_) fun t ht => ?_
  · rcases lt_trichotomy t 0 with h | rfl | h
    · refine ⟨-t, by linarith, fun u hu v hv => ?_⟩
      have hb' {w : ℝ} (hw : w ∈ Icc (-a) b ∩ ball t (-t)) : w ≤ 0 ∧ -w ∈ Icc 0 a := by
        have := hw.2
        rw [mem_ball, Real.dist_eq, abs_lt] at this
        exact ⟨by linarith, by linarith, by linarith [hw.1.1]⟩
      rw [hδ1 (hb' hu).1, hδ1 (hb' hv).1, hγ _ (hb' hu).2 _ (hb' hv).2, ← abs_neg]
      congr 1; ring
    · refine ⟨c, hc, fun u hu v hv => ?_⟩
      wlog huv : u ≤ v generalizing u v
      · rw [dist_comm, abs_sub_comm]
        exact this v hv u hu (le_of_not_ge huv)
      have hu' := hu.2
      have hv' := hv.2
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hu' hv'
      rcases le_or_gt v 0 with h1 | h1
      · rw [hδ1 h1, hδ1 (huv.trans h1),
      hγ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩,
          ← abs_neg]
        congr 1; ring
      rcases le_or_gt 0 u with h2 | h2
      · rw [hδ2 h1.le, hδ2 h2, hη _ ⟨h2, hu.1.2⟩ _ ⟨h1.le, hv.1.2⟩]
      · rw [hδ1 h2.le, hδ2 h1.le, near (by linarith) (by linarith) h1 hv'.2.le, abs_sub_comm,
          abs_of_pos (by linarith)]
        ring
    · refine ⟨t, h, fun u hu v hv => ?_⟩
      have hb' {w : ℝ} (hw : w ∈ Icc (-a) b ∩ ball t t) : 0 ≤ w := by
        have := hw.2
        rw [mem_ball, Real.dist_eq, abs_lt] at this
        linarith
      rw [hδ2 (hb' hu), hδ2 (hb' hv), hη _ ⟨hb' hu, hu.1.2⟩ _ ⟨hb' hv, hv.1.2⟩]
  · rcases le_total t 0 with h | h
    · rw [hδ1 h]; exact hγU ⟨by linarith, by linarith [ht.1]⟩
    · rw [hδ2 h]; exact hηU ⟨h, ht.2⟩

/-- If two shortest paths in a normal region form the angle `π`, then the distance of their end
points is the sum of their lengths. -/
theorem IsNormalRegion.dist_eq_add_of_upperAngle_eq_pi (hU : IsNormalRegion κ U) {γ η : ℝ → X}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) (hγU : MapsTo γ (Icc 0 a) U)
    (hηU : MapsTo η (Icc 0 b) U) (hθ : upperAngle γ η = π) : dist (γ a) (η b) = a + b := by
  have := hU.isShortestOn_of_upperAngle_eq_pi ha hb hγ hη h0 hγU hηU hθ (-a) ⟨le_rfl, by linarith⟩ b
    ⟨by linarith, le_rfl⟩
  rw [abs_sub_comm, sub_neg_eq_add, abs_of_pos (add_pos hb ha), add_comm] at this
  simpa [ha.le, hb.not_ge] using this

/-! ### Contractibility -/

/-- **Normal regions are contractible**: the shortest paths to a point of the region define a
contraction (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Remark 9.1.18). -/
theorem IsNormalRegion.exists_contraction (hU : IsNormalRegion κ U) (hp : p ∈ U) :
    ∃ H : ContinuousMap.Homotopy (ContinuousMap.id U) (ContinuousMap.const U ⟨p, hp⟩),
      ∀ x : U, ∃ γ : ℝ → X, IsGeodesicSegment γ (x : X) p ∧
        ∀ t : unitInterval, (H (t, x) : X) = γ t := by
  classical
  choose! G hG using fun (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) =>
    hU.exists_isGeodesicSegment hx hy
  have hcont : Continuous fun q : unitInterval × U => G q.2 p q.1 :=
    (hU.continuousOn_geodesicSegment hG).comp_continuous
      (f := fun q : unitInterval × U => ((q.2 : X), p, (q.1 : ℝ))) (by fun_prop)
      fun q => ⟨q.2.2, hp, q.1.2⟩
  refine ⟨⟨⟨fun q => ⟨G q.2 p q.1, hU.mapsTo q.2.2 hp (hG _ q.2.2 _ hp) q.1.2⟩,
    hcont.subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩,
    fun x => ⟨G x p, hG _ x.2 _ hp, fun t => rfl⟩⟩
  · exact (hG _ x.2 _ hp).source
  · exact (hG _ x.2 _ hp).target

/-- **Normal regions are contractible.** -/
theorem IsNormalRegion.contractibleSpace (hU : IsNormalRegion κ U) (hne : U.Nonempty) :
    ContractibleSpace U := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨H, -⟩ := hU.exists_contraction hp
  have : Nonempty U := ⟨⟨p, hp⟩⟩
  exact (contractible_iff_id_nullhomotopic U).2 ⟨⟨p, hp⟩, ⟨H⟩⟩

/-- **Normal balls are contractible.** -/
theorem IsNormalBall.contractibleSpace {r : ℝ} (h : IsNormalBall κ p r) :
    ContractibleSpace (ball p r) := h.isNormalRegion.contractibleSpace ⟨p, mem_ball_self h.pos⟩

/-- **Spaces of curvature bounded above are strongly locally contractible**: small balls are
contractible. In particular they are locally simply connected. -/
theorem CurvatureBoundedAbove.stronglyLocallyContractibleSpace [CurvatureBoundedAbove X] :
    StronglyLocallyContractibleSpace X where
  contractible_basis p := by
    rw [hasBasis_self]
    intro t ht
    obtain ⟨κ, r, h, hr⟩ := CurvatureBoundedAbove.exists_isNormalBall p ht
    exact ⟨ball p r, ball_mem_nhds _ h.pos, h.contractibleSpace, hr⟩

end TopComb.NormalBalls
