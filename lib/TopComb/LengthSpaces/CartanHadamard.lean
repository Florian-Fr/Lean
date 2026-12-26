module

public import TopComb.LengthSpaces.LocalIsometries
public import TopComb.LengthSpaces.Patchwork
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.MetricSpace.Length.Lipschitz

/-!
# The theorem of Cartan and Hadamard

Let `X` be a complete metric space in which every point has a ball that is a convex region, for
example a complete space of curvature at most `κ` for some `κ ≤ 0`. The geodesics of constant speed
`[0, 1] → X` that start at a point `p` form a space `geodesicsFrom p` with the uniform metric.

* `isMetricLocalIsometry_eval`, `completeSpace_geodesicsFrom`, `contractibleSpace_geodesicsFrom`:
  this space is complete and contractible, and the map to the end point is a local isometry.
* `isCoveringMap_eval`: so this map is a covering map. In particular the universal covering of a
  complete connected space of nonpositive curvature is contractible.
* `isGeodesicSpace_of_simplyConnectedSpace`, `uniqueBelow_of_simplyConnectedSpace`: a simply
  connected complete length space of this kind is a geodesic space with unique shortest paths.
* `isCATSpace_of_simplyConnectedSpace`: **the theorem of Cartan and Hadamard**. A complete simply
  connected length space of curvature at most `κ`, where `κ ≤ 0`, is a CAT(κ) space.
* `isShortestOn_of_simplyConnectedSpace`: in such a space every geodesic is a shortest path.

The results are Theorems 9.2.2 and 9.2.9 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001). There the first of them is proved for locally compact spaces. The general case is
due to S. Alexander and R. Bishop, *The Hadamard–Cartan theorem in locally convex metric spaces*
(1990).
-/

@[expose] public section

open Real Set Filter TauCeti Topology unitInterval

namespace TopComb.LengthSpaces

variable {X : Type*} [MetricSpace X] {p : X}

/-- A continuous curve that locally has speed at most `K` has speed at most `K`. -/
private theorem dist_le_of_eventually {Y : Type*} [MetricSpace Y] {c : ℝ → Y} {K a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (h : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, dist (c t) (c s) ≤ K * (s - t)) :
    dist (c a) (c b) ≤ K * (b - a) := by
  have key : Icc a b ⊆ {s | dist (c a) (c s) ≤ K * (s - a)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simp) fun t ht => ?_
    · have h1 : ContinuousOn (fun s => dist (c a) (c s) - K * (s - a)) (Icc a b) :=
        ((continuous_const.dist continuous_id).comp_continuousOn hc).sub (by fun_prop)
      rw [inter_comm]
      convert h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ))) using 1
      ext s
      simp
    · filter_upwards [h t ht.2] with s hs
      have h2 : dist (c a) (c t) ≤ K * (t - a) := ht.1
      change dist (c a) (c s) ≤ K * (s - a)
      linarith [dist_triangle (c a) (c t) (c s)]
  exact key (right_mem_Icc.2 hab)

namespace IsWindowGeodesic

variable {h ℓ T : ℝ} {γ α : ℝ → X}

theorem congr (hγ : IsWindowGeodesic h ℓ γ T) (hα : EqOn α γ (Icc 0 T)) :
    IsWindowGeodesic h ℓ α T := fun u hu v hv huv => by
  rw [hα hu, hα hv, hγ u hu v hv huv]

/-- A piece of a geodesic is a geodesic. -/
theorem comp_add {a b : ℝ} (hγ : IsWindowGeodesic h ℓ γ T) (ha : 0 ≤ a) (hb : a + b ≤ T) :
    IsWindowGeodesic h ℓ (fun s => γ (a + s)) b := fun u hu v hv huv => by
  rw [hγ _ ⟨add_nonneg ha hu.1, by linarith [hu.2]⟩ _ ⟨add_nonneg ha hv.1, by linarith [hv.2]⟩
    (by rwa [add_sub_add_left_eq_sub]), add_sub_add_left_eq_sub]

/-- A geodesic of speed `ℓ` increases distances at most by the factor `ℓ`. -/
theorem dist_apply_le (hγ : IsWindowGeodesic h ℓ γ T) (hh : 0 < h) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ T) : dist (γ u) (γ v) ≤ ℓ * (v - u) := by
  refine dist_le_of_eventually huv ((hγ.continuousOn hh).mono (Icc_subset_Icc hu hv))
    fun t ht => ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht.2 (lt_add_of_pos_right t hh))] with s hs
  have h1 := lt_min_iff.1 hs.2
  have h2 : |t - s| = s - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hs.1)]
  rw [hγ t ⟨hu.trans ht.1, ht.2.le.trans hv⟩ s ⟨(hu.trans ht.1).trans hs.1.le, h1.1.le.trans hv⟩
    (by rw [h2]; linarith), h2]

end IsWindowGeodesic

/-! ### The space of geodesics with a given initial point -/

/-- The geodesics `[0, 1] → X` of constant speed that start at `p`, as a subset of `C([0, 1], X)`
with the uniform metric. -/
def geodesicsFrom (p : X) : Set C(I, X) :=
  {γ | γ 0 = p ∧ ∃ h > 0, ∃ ℓ, IsWindowGeodesic h ℓ (IccExtend zero_le_one γ) 1}

/-- The speed of a geodesic. -/
noncomputable def geodesicSpeed (γ : geodesicsFrom p) : ℝ := γ.2.2.choose_spec.2.choose

theorem exists_isWindowGeodesic (γ : geodesicsFrom p) :
    ∃ h > 0, IsWindowGeodesic h (geodesicSpeed γ) (IccExtend zero_le_one γ.1) 1 :=
  ⟨_, γ.2.2.choose_spec.1, γ.2.2.choose_spec.2.choose_spec⟩

private theorem ext_apply (γ : C(I, X)) (t : I) : IccExtend zero_le_one γ (t : ℝ) = γ t :=
  IccExtend_val _ _ _

private theorem ext_zero (γ : C(I, X)) : IccExtend zero_le_one γ (0 : ℝ) = γ 0 :=
  ext_apply γ 0

private theorem ext_one (γ : C(I, X)) : IccExtend zero_le_one γ (1 : ℝ) = γ 1 :=
  ext_apply γ 1

/-- A geodesic on `[0, 1]`, given as a function on `ℝ`, as an element of the space of geodesics. -/
private theorem exists_mem_geodesicsFrom {h ℓ : ℝ} {α : ℝ → X} (hh : 0 < h)
    (hα : IsWindowGeodesic h ℓ α 1) (h0 : α 0 = p) :
    ∃ γ ∈ geodesicsFrom p, ∀ t : I, γ t = α t := by
  let γ : C(I, X) := ⟨fun t => α t, (hα.continuousOn hh).comp_continuous continuous_subtype_val
    fun t => t.2⟩
  exact ⟨γ, ⟨h0, h, hh, ℓ, hα.congr fun t ht => ext_apply γ ⟨t, ht⟩⟩, fun _ => rfl⟩

section Local

variable (hloc : ∀ p : X, ∃ r > 0, IsConvexRegion (Metric.ball p r))
include hloc

/-- Geodesics near a given geodesic: the distance is convex, and all end points near the given end
point occur. -/
private theorem exists_radius [CompleteSpace X] (γ : geodesicsFrom p) : ∃ ρ > 0,
    (∀ α β : geodesicsFrom p, dist α γ < ρ → dist β γ < ρ → ∀ t : I,
      dist (α.1 t) (β.1 t) ≤ t * dist (α.1 1) (β.1 1)) ∧
    ∀ q, dist q (γ.1 1) ≤ ρ / 8 → ∃ α : geodesicsFrom p, α.1 1 = q ∧ dist α γ ≤ ρ / 8 := by
  obtain ⟨h, hh, hγ⟩ := exists_isWindowGeodesic γ
  obtain ⟨ρ, hρ, hreg, η, hη, hnear⟩ := hγ.exists_near hloc hh
  refine ⟨ρ, hρ, fun α β hαγ hβγ t => ?_, fun q hq => ?_⟩
  · obtain ⟨h₁, hh₁, hα⟩ := exists_isWindowGeodesic α
    obtain ⟨h₂, hh₂, hβ⟩ := exists_isWindowGeodesic β
    have := hα.dist_le hβ hh₁ hh₂ one_pos (fun t ht => by
      obtain ⟨U, hUo, hU, hUb⟩ := hreg t ht
      have e (δ : C(I, X)) : IccExtend zero_le_one δ t = δ ⟨t, ht⟩ := ext_apply δ ⟨t, ht⟩
      rw [e] at hUb
      refine ⟨U, hUo, hU, ?_, ?_⟩
      · rw [e]; exact hUb ((ContinuousMap.dist_apply_le_dist _).trans_lt hαγ)
      · rw [e]; exact hUb ((ContinuousMap.dist_apply_le_dist _).trans_lt hβγ)) t.2
    rwa [ext_zero, ext_zero, α.2.1, β.2.1, dist_self, mul_zero, zero_add, ext_one, ext_one, div_one,
      ext_apply, ext_apply] at this
  · rw [← ext_one] at hq
    obtain ⟨α, ℓ', h1, h2, h3, h4⟩ := hnear q hq
    obtain ⟨α', hα', e⟩ := exists_mem_geodesicsFrom hη h1 (h2.trans ((ext_zero _).trans γ.2.1))
    refine ⟨⟨α', hα'⟩, (e 1).trans h3, (ContinuousMap.dist_le (by positivity)).2 fun t => ?_⟩
    rw [e, ← ext_apply]
    exact h4 t t.2

/-- **The map to the end point is a local isometry** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Lemma 9.2.4). -/
theorem isMetricLocalIsometry_eval [CompleteSpace X] (p : X) :
    IsMetricLocalIsometry fun γ : geodesicsFrom p => γ.1 1 := fun γ => by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_radius hloc γ
  have hd (α β : geodesicsFrom p) (hα : dist α γ < ρ) (hβ : dist β γ < ρ) :
      dist (α.1 1) (β.1 1) = dist α β := by
    refine le_antisymm (ContinuousMap.dist_apply_le_dist (f := α.1) (g := β.1) 1)
      ((ContinuousMap.dist_le dist_nonneg).2 fun t => ?_)
    exact (h1 α β hα hβ t).trans (mul_le_of_le_one_left dist_nonneg t.2.2)
  refine ⟨ρ / 8, by positivity, fun α hα β hβ => ?_, fun q hq => ?_⟩
  · rw [Metric.mem_ball] at hα hβ
    exact hd α β (by linarith) (by linarith)
  · obtain ⟨α, hα, hαγ⟩ := h2 q (Metric.mem_ball.1 hq).le
    refine ⟨α, ?_, hα⟩
    rw [Metric.mem_ball, ← hd α γ (by linarith) (by rwa [dist_self]), hα]
    exact hq

/-- Geodesics near a continuous curve are shortest paths on intervals of a common length. -/
private theorem exists_common_window (c : C(I, X)) : ∃ ρ > 0, ∃ δ > 0, δ ≤ 1 ∧
    ∀ α ∈ geodesicsFrom p, dist α c < ρ →
      ∃ ℓ, IsWindowGeodesic δ ℓ (IccExtend zero_le_one α) 1 := by
  choose R hR hreg using hloc
  obtain ⟨ρ, hρ, hleb⟩ := lebesgue_number_lemma_of_metric (s := range c)
    (c := fun p => Metric.ball p (R p)) (isCompact_range c.continuous)
    (fun p => Metric.isOpen_ball) fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hR x)⟩
  obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous c.continuous) (ρ / 2) (by positivity)
  refine ⟨ρ / 2, by positivity, min (δ / 2) 1, by positivity, min_le_right _ _,
    fun α hα hαc => ?_⟩
  obtain ⟨h, hh, hw⟩ := exists_isWindowGeodesic ⟨α, hα⟩
  refine ⟨geodesicSpeed ⟨α, hα⟩, fun u hu v hv huv => ?_⟩
  wlog huv' : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]
    exact this v hv u hu (by rwa [abs_sub_comm]) (le_of_not_ge huv')
  rcases huv'.eq_or_lt with rfl | hlt
  · simp
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at huv ⊢
  have huvδ : v - u ≤ δ / 2 := huv.trans (min_le_left _ _)
  obtain ⟨x, hx⟩ := hleb _ (mem_range_self ⟨u, hu⟩)
  have hw' := (hw.comp_add (a := u) (b := v - u) hu.1 (by linarith [hv.2])).of_mapsTo hh
    (sub_pos.2 hlt) Metric.isOpen_ball (hreg x) fun s hs => hx (by
      have hs' : u + s ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg hu.1 hs.1, by linarith [hs.2, hv.2]⟩
      change IccExtend zero_le_one α (u + s) ∈ _
      rw [ext_apply α ⟨u + s, hs'⟩, Metric.mem_ball]
      have h1 : dist (c ⟨u + s, hs'⟩) (c ⟨u, hu⟩) < ρ / 2 := hcδ (by
        rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
        linarith [hs.2])
      have h2 : dist (α ⟨u + s, hs'⟩) (c ⟨u + s, hs'⟩) ≤ dist α c :=
        ContinuousMap.dist_apply_le_dist _
      linarith [dist_triangle (α ⟨u + s, hs'⟩) (c ⟨u + s, hs'⟩) (c ⟨u, hu⟩)])
  have h3 := hw' 0 ⟨le_rfl, by linarith⟩ (v - u) ⟨by linarith, le_rfl⟩ (by
    rw [zero_sub, abs_neg, abs_of_pos (sub_pos.2 hlt)])
  beta_reduce at h3
  rwa [zero_sub, abs_neg, abs_of_pos (sub_pos.2 hlt), add_zero, add_sub_cancel] at h3

/-- The space of geodesics is complete. -/
theorem completeSpace_geodesicsFrom [CompleteSpace X] (p : X) :
    CompleteSpace (geodesicsFrom p) := by
  suffices h : IsClosed (geodesicsFrom p) from h.completeSpace_coe
  refine isClosed_of_closure_subset fun c hc => ?_
  obtain ⟨ρ, hρ, δ, hδ, hδ1, hw⟩ := exists_common_window (p := p) hloc c
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδm : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, hδ1⟩
  -- a closed condition that characterizes the geodesics
  set F : Set C(I, X) := {α | α 0 = p ∧ ∀ u v : I, |(u : ℝ) - v| ≤ δ →
    dist (α u) (α v) * δ = dist (α 0) (α ⟨δ, hδm⟩) * |(u : ℝ) - v|} with hF
  have hFc : IsClosed F := by
    have h1 (t : I) : Continuous fun α : C(I, X) => α t := by fun_prop
    rw [hF, ofPred_and]
    refine (isClosed_eq (h1 0) continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (((h1 u).dist (h1 v)).mul_const _) (((h1 0).dist (h1 _)).mul_const _)
  have hsub : geodesicsFrom p ∩ Metric.ball c ρ ⊆ F := fun α hα => by
    obtain ⟨ℓ, hℓ⟩ := hw α hα.1 hα.2
    refine ⟨hα.1.1, fun u v huv => ?_⟩
    have h1 := hℓ u u.2 v v.2 huv
    have h2 := hℓ 0 h0 δ hδm (by rw [zero_sub, abs_neg, abs_of_pos hδ])
    rw [ext_apply, ext_apply] at h1
    rw [ext_zero, ext_apply α ⟨δ, hδm⟩, zero_sub, abs_neg, abs_of_pos hδ] at h2
    rw [h1, h2]; ring
  have hcF : c ∈ F := by
    refine hFc.closure_subset_iff.2 hsub (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨α, hα, h⟩ := Metric.mem_closure_iff.1 hc (min ε ρ) (lt_min hε hρ)
    exact ⟨α, ⟨hα, by rw [Metric.mem_ball']; exact h.trans_le (min_le_right _ _)⟩,
      h.trans_le (min_le_left _ _)⟩
  refine ⟨hcF.1, δ, hδ, dist (c 0) (c ⟨δ, hδm⟩) / δ, fun u hu v hv huv => ?_⟩
  rw [ext_apply c ⟨u, hu⟩, ext_apply c ⟨v, hv⟩, div_mul_eq_mul_div, eq_div_iff hδ.ne']
  exact hcF.2 ⟨u, hu⟩ ⟨v, hv⟩ huv

omit hloc in
/-- The space of geodesics from a point is contractible. -/
theorem contractibleSpace_geodesicsFrom (p : X) : ContractibleSpace (geodesicsFrom p) := by
  -- the geodesic `t ↦ γ (s t)`
  let F : C(I × geodesicsFrom p, C(I, X)) := ContinuousMap.curry
    ⟨fun q => q.1.2.1 (q.1.1 * q.2), by fun_prop⟩
  have hF (q : I × geodesicsFrom p) : F q ∈ geodesicsFrom p := by
    obtain ⟨h, hh, hγ⟩ := exists_isWindowGeodesic q.2
    refine ⟨?_, h, hh, q.1 * geodesicSpeed q.2, fun u hu v hv huv => ?_⟩
    · change q.2.1 (q.1 * 0) = p; rw [mul_zero]; exact q.2.2.1
    · rw [ext_apply _ ⟨u, hu⟩, ext_apply _ ⟨v, hv⟩]
      change dist (q.2.1 (q.1 * ⟨u, hu⟩)) (q.2.1 (q.1 * ⟨v, hv⟩)) = _
      have e : ((q.1 * ⟨u, hu⟩ : I) : ℝ) - ((q.1 * ⟨v, hv⟩ : I) : ℝ) = q.1 * (u - v) := by
        change (q.1 : ℝ) * u - q.1 * v = _; ring
      rw [← ext_apply, ← ext_apply, hγ _ (Subtype.property _) _ (Subtype.property _), e, abs_mul,
        abs_of_nonneg q.1.2.1]
      · ring
      · rw [e, abs_mul, abs_of_nonneg q.1.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) q.1.2.2).trans huv
  let H : C(I × geodesicsFrom p, geodesicsFrom p) := ⟨fun q => ⟨F q, hF q⟩, by fun_prop⟩
  have hconst : ContinuousMap.const I p ∈ geodesicsFrom p :=
    ⟨rfl, 1, one_pos, 0, fun u hu v hv _ => by
      rw [ext_apply _ ⟨u, hu⟩, ext_apply _ ⟨v, hv⟩]; simp⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, hconst⟩, ContinuousMap.Homotopic.symm ⟨⟨H,
    fun γ => ?_, fun γ => ?_⟩⟩⟩
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    change γ.1 (0 * t) = p
    rw [zero_mul]; exact γ.2.1
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    change γ.1 (1 * t) = γ.1 t
    rw [one_mul]

/-- **The map to the end point is a covering map.** Since the space of geodesics from `p` is
contractible, it is the universal covering of the path component of `p`. -/
theorem isCoveringMap_eval [CompleteSpace X] (p : X) :
    IsCoveringMap fun γ : geodesicsFrom p => γ.1 1 :=
  have := completeSpace_geodesicsFrom hloc p
  (isMetricLocalIsometry_eval hloc p).isCoveringMap hloc

/-- The speed is locally Lipschitz with constant one. -/
private theorem exists_abs_speed_sub_le [CompleteSpace X] (γ : geodesicsFrom p) : ∃ ρ > 0,
    ∀ α β : geodesicsFrom p, dist α γ < ρ → dist β γ < ρ →
      dist (geodesicSpeed α) (geodesicSpeed β) ≤ dist α β := by
  obtain ⟨ρ, hρ, h1, -⟩ := exists_radius hloc γ
  have key (α β : geodesicsFrom p) (hα : dist α γ < ρ) (hβ : dist β γ < ρ) :
      geodesicSpeed α ≤ geodesicSpeed β + dist α β := by
    obtain ⟨h₁, hh₁, w₁⟩ := exists_isWindowGeodesic α
    obtain ⟨h₂, hh₂, w₂⟩ := exists_isWindowGeodesic β
    set t := min (min h₁ h₂) 1 with ht
    have ht0 : 0 < t := by positivity
    have htm : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, min_le_right _ _⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have e : |0 - t| = t := by rw [zero_sub, abs_neg, abs_of_pos ht0]
    have k1 := w₁ 0 h0 t htm (by rw [e]; exact (min_le_left _ _).trans (min_le_left _ _))
    have k2 := w₂ 0 h0 t htm (by rw [e]; exact (min_le_left _ _).trans (min_le_right _ _))
    rw [ext_zero, ext_apply _ ⟨t, htm⟩, e] at k1 k2
    rw [α.2.1] at k1
    rw [β.2.1] at k2
    have k3 := h1 α β hα hβ ⟨t, htm⟩
    have k4 : dist (α.1 1) (β.1 1) ≤ dist α β :=
      ContinuousMap.dist_apply_le_dist (f := α.1) (g := β.1) 1
    have k5 := mul_le_mul_of_nonneg_left k4 ht0.le
    have k6 := dist_triangle p (β.1 ⟨t, htm⟩) (α.1 ⟨t, htm⟩)
    rw [dist_comm (β.1 _)] at k6
    refine le_of_mul_le_mul_right ?_ ht0
    change dist (α.1 ⟨t, htm⟩) (β.1 ⟨t, htm⟩) ≤ t * dist (α.1 1) (β.1 1) at k3
    linarith
  refine ⟨ρ, hρ, fun α β hα hβ => ?_⟩
  rw [Real.dist_eq, abs_le]
  have := key β α hβ hα
  rw [dist_comm] at this
  constructor <;> linarith [key α β hα hβ]

end Local

/-! ### Simply connected spaces -/

section SimplyConnected

variable [CompleteSpace X] [SimplyConnectedSpace X]
  (hloc : ∀ p : X, ∃ r > 0, IsConvexRegion (Metric.ball p r))
include hloc

private theorem bijective_eval (p : X) :
    Function.Bijective fun γ : geodesicsFrom p => γ.1 1 :=
  have := contractibleSpace_geodesicsFrom p
  bijective_of_isCoveringMap (isCoveringMap_eval hloc p)

/-- A geodesic is not longer than any other curve with the same end points. -/
private theorem speed_le [IsLengthSpace X] (γ : geodesicsFrom p) :
    geodesicSpeed γ ≤ dist p (γ.1 1) := by
  have := completeSpace_geodesicsFrom hloc p
  have hiso := isMetricLocalIsometry_eval hloc p
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hr0 : 0 < r := dist_nonneg.trans_lt hr
  obtain ⟨f, f0, f1, hf⟩ := IsLengthSpace.exists_lipschitz_path hr
  have hconst : ContinuousMap.const I p ∈ geodesicsFrom p :=
    ⟨rfl, 1, one_pos, 0, fun u hu v hv _ => by
      rw [ext_apply _ ⟨u, hu⟩, ext_apply _ ⟨v, hv⟩]; simp⟩
  -- the lift of the curve
  have hm {u : ℝ} (hu : u ∈ Icc 0 r) : u / r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu.1 hr0.le, (div_le_one hr0).2 hu.2⟩
  obtain ⟨g, g0, g1, g2⟩ := hiso.exists_lift (c := fun u => IccExtend zero_le_one f (u / r))
    (e := ⟨_, hconst⟩) hr0.le (fun u hu v hv => by
      rw [ext_apply f ⟨_, hm hu⟩, ext_apply f ⟨_, hm hv⟩]
      refine (hf.dist_le_mul _ _).trans_eq ?_
      rw [Real.coe_toNNReal _ hr0.le, Subtype.dist_eq, Real.dist_eq, ← sub_div, abs_div,
        abs_of_pos hr0, mul_div_cancel₀ _ hr0.ne'])
    (by rw [zero_div, ext_zero, f0]; rfl)
  have hgr : g r = γ := (bijective_eval hloc p).1 (by
    change (g r).1 1 = γ.1 1
    rw [g1 r ⟨hr0.le, le_rfl⟩, div_self hr0.ne', ext_one, f1])
  have hgc : ContinuousOn g (Icc 0 r) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact g2 u hu v hv).continuousOn
  have hsc : Continuous (geodesicSpeed (p := p)) := continuous_iff_continuousAt.2 fun α => by
    obtain ⟨ρ, hρ, h⟩ := exists_abs_speed_sub_le hloc α
    refine Metric.continuousAt_iff.2 fun ε hε => ⟨min ε ρ, lt_min hε hρ, fun β hβ => ?_⟩
    exact (h β α (hβ.trans_le (min_le_right _ _)) (by rwa [dist_self])).trans_lt
      (hβ.trans_le (min_le_left _ _))
  have key := dist_le_of_eventually (c := fun u => geodesicSpeed (g u)) (K := 1) hr0.le
    (hsc.comp_continuousOn hgc) fun t ht => by
      obtain ⟨ρ, hρ, h⟩ := exists_abs_speed_sub_le hloc (g t)
      filter_upwards [Ioo_mem_nhdsGT (lt_min ht.2 (lt_add_of_pos_right t hρ))] with s hs
      have hs' := lt_min_iff.1 hs.2
      have h1 := g2 t ⟨ht.1, ht.2.le⟩ s ⟨ht.1.trans hs.1.le, hs'.1.le⟩
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hs.1)] at h1
      rw [one_mul]
      refine (h (g t) (g s) (by rwa [dist_self]) ?_).trans h1
      rw [dist_comm]; linarith
  have hs0 : geodesicSpeed (g 0) = 0 := by
    obtain ⟨h, hh, hw⟩ := exists_isWindowGeodesic (g 0)
    have ht : min h 1 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_right _ _⟩
    have ht0 : 0 < min h 1 := by positivity
    have := hw 0 ⟨le_rfl, zero_le_one⟩ _ ht (by
      rw [zero_sub, abs_neg, abs_of_pos ht0]; exact min_le_left _ _)
    rw [zero_sub, abs_neg, abs_of_pos ht0, ext_zero, ext_apply _ ⟨_, ht⟩] at this
    have h1 : (g 0).1 0 = (g 0).1 ⟨_, ht⟩ := by rw [g0]; rfl
    rw [h1, dist_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_right ht0.ne'
  rw [hs0, hgr, Real.dist_eq, zero_sub, abs_neg, one_mul, sub_zero] at key
  exact (le_abs_self _).trans key

/-- **In a complete simply connected length space that is locally convex, geodesics are shortest
paths** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 9.2.2). -/
theorem isGeodesicSegment_of_mem_geodesicsFrom [IsLengthSpace X] (γ : geodesicsFrom p) :
    IsGeodesicSegment (IccExtend zero_le_one γ.1) p (γ.1 1) := by
  obtain ⟨h, hh, hw⟩ := exists_isWindowGeodesic γ
  have hle := speed_le hloc γ
  refine ⟨(ext_zero _).trans γ.2.1, ext_one _, fun u hu v hv => ?_⟩
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]
    exact this v hv u hu (le_of_not_ge huv)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
  have h1 := hw.dist_apply_le hh le_rfl hu.1 hu.2
  have h2 := hw.dist_apply_le hh hu.1 huv hv.2
  have h3 := hw.dist_apply_le hh hv.1 hv.2 le_rfl
  rw [ext_zero, γ.2.1] at h1
  rw [ext_one] at h3
  have h4 := dist_triangle4 p (IccExtend zero_le_one γ.1 u) (IccExtend zero_le_one γ.1 v) (γ.1 1)
  have h5 : geodesicSpeed γ = dist p (γ.1 1) := le_antisymm hle (by linarith)
  rw [h5] at h1 h2 h3
  linarith

omit [CompleteSpace X] [SimplyConnectedSpace X] hloc in
private theorem exists_of_isGeodesicSegment {q : X} {μ : ℝ → X} (hμ : IsGeodesicSegment μ p q) :
    ∃ γ : geodesicsFrom p, γ.1 1 = q ∧ ∀ t : I, γ.1 t = μ t := by
  have h1 := IsWindowGeodesic.of_isGeodesicSegment hμ one_pos 1
  simp only [div_one] at h1
  obtain ⟨γ, hγ, e⟩ := exists_mem_geodesicsFrom one_pos h1 hμ.source
  exact ⟨⟨γ, hγ⟩, (e 1).trans hμ.target, e⟩

/-- A complete simply connected length space that is locally convex is a geodesic space. -/
theorem isGeodesicSpace_of_simplyConnectedSpace [IsLengthSpace X] : IsGeodesicSpace X :=
  ⟨fun p q => by
    obtain ⟨γ, rfl⟩ := (bijective_eval hloc p).2 q
    exact ⟨_, isGeodesicSegment_of_mem_geodesicsFrom hloc γ⟩⟩

/-- In a complete simply connected space that is locally convex, two geodesic segments with the same
end points agree. -/
theorem eqOn_of_simplyConnectedSpace {q : X} {μ ν : ℝ → X} (hμ : IsGeodesicSegment μ p q)
    (hν : IsGeodesicSegment ν p q) : EqOn μ ν (Icc 0 1) := fun t ht => by
  obtain ⟨α, h1, h2⟩ := exists_of_isGeodesicSegment hμ
  obtain ⟨β, h3, h4⟩ := exists_of_isGeodesicSegment hν
  have : α = β := (bijective_eval hloc p).1 (h1.trans h3.symm)
  rw [← h2 ⟨t, ht⟩, ← h4 ⟨t, ht⟩, this]

/-- Shortest paths in a complete simply connected length space that is locally convex are unique. -/
theorem uniqueBelow_of_simplyConnectedSpace [IsLengthSpace X] (κ : ℝ) : UniqueBelow κ X := by
  have := isGeodesicSpace_of_simplyConnectedSpace hloc
  intro x y m m' _ hm hm' e
  obtain ⟨μ, hμ, s, hs, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
  obtain ⟨ν, hν, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm'
  rw [hμ.dist_source_apply hs, hν.dist_source_apply ht] at e
  rw [eqOn_of_simplyConnectedSpace hloc hμ hν hs]
  rcases eq_or_ne (dist x y) 0 with h0 | h0
  · refine dist_eq_zero.1 ?_
    rw [hν.dist_eq s hs t ht, h0, mul_zero]
  · rw [mul_right_cancel₀ h0 e]

end SimplyConnected

variable {κ : ℝ}

/-- **The theorem of Cartan and Hadamard.** A complete simply connected length space of curvature at
most `κ`, where `κ ≤ 0`, is a CAT(κ) space (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 9.2.9). -/
theorem isCATSpace_of_simplyConnectedSpace [CompleteSpace X] [SimplyConnectedSpace X]
    [IsLengthSpace X] [CurvatureLE κ X] (hκ : κ ≤ 0) : IsCATSpace κ X := by
  have hloc := CurvatureLE.exists_isConvexRegion (X := X) hκ
  -- the inverse of the map to the end point
  let e (p : X) : geodesicsFrom p ≃ₜ X :=
    (Equiv.ofBijective _ (bijective_eval hloc p)).toHomeomorphOfContinuousOpen
      (isCoveringMap_eval hloc p).continuous (isCoveringMap_eval hloc p).isOpenMap
  have he (p q : X) : ((e p).symm q).1 1 = q := (e p).apply_symm_apply q
  refine isCATSpace_of_continuousOn (uniqueBelow_of_simplyConnectedSpace hloc κ)
    (fun p q => IccExtend zero_le_one ((e p).symm q).1) (fun p q _ => ?_) fun p => ?_
  · have := isGeodesicSegment_of_mem_geodesicsFrom hloc ((e p).symm q)
    rwa [he] at this
  · have : Continuous fun q : X × ℝ => ((e p).symm q.1).1 (projIcc 0 1 zero_le_one q.2) := by
      have h1 : Continuous fun q : X × ℝ => ((e p).symm q.1).1 :=
        continuous_subtype_val.comp ((e p).symm.continuous.comp continuous_fst)
      have h2 : Continuous fun q : X × ℝ => projIcc (0 : ℝ) 1 zero_le_one q.2 :=
        continuous_projIcc.comp continuous_snd
      exact h1.eval h2
    exact this.continuousOn

/-- In a complete simply connected length space of curvature at most `κ`, where `κ ≤ 0`, every
geodesic is a shortest path. -/
theorem isShortestOn_of_simplyConnectedSpace [CompleteSpace X] [SimplyConnectedSpace X]
    [IsLengthSpace X] [CurvatureLE κ X] (hκ : κ ≤ 0) {γ : ℝ → X} {d : ℝ} (hd : 0 ≤ d)
    (hγ : IsLocalGeodesicOn γ (Icc 0 d)) : IsShortestOn γ (Icc 0 d) :=
  have := isCATSpace_of_simplyConnectedSpace (X := X) hκ
  IsCATSpace.isShortestOn_of_isLocalGeodesicOn (κ := κ) hd
    (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos) hγ

end TopComb.LengthSpaces
