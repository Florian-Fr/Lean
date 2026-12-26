module

public import TopComb.PointedConvergence.Nets
public import TopComb.LengthSpaces.HopfRinow
public import TopComb.LengthStructures.FiniteDistance

/-!
# Limits of pointed spaces: uniqueness, completeness, length spaces

If the pointed spaces `(X i, p i)` converge to `(Y, q)` and to `(Z, o)`, then there are
approximations `Y → Z` with arbitrarily small errors on arbitrarily large balls. If `Y` is proper
and `Z` is complete, a limit of these maps along an ultrafilter is an isometry of `Y` onto `Z`. So
the limit is unique up to an isometry that preserves the base points.

## Main results

* `TendstoPointed.pointedIsometric`: uniqueness of the limit.
* `tendstoPointed_completion_iff`: the completion of a limit is a limit.
* `TendstoPointed.isLengthSpace`: complete limits of length spaces are length spaces.
* `TendstoPointed.isGeodesicSpace`: complete limits of proper length spaces are geodesic.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorems 8.1.7 and 8.1.9
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.MetricConvergence TopComb.LengthSpaces
  TopComb.LengthStructures

namespace TopComb.PointedConvergence

/-! ### Approximations between two spaces -/

/-- Let `Y` be a proper and `Z` a complete metric space. If for all `r` and `ε > 0` there is a map
`Y → Z` that sends `q` to `o` and is an approximation on the ball of radius `r` with error `ε`, then
there is an isometry of `Y` onto `Z` that sends `q` to `o`. -/
theorem pointedIsometric_of_forall_isPointedApprox {Y Z : Type*} [MetricSpace Y] [ProperSpace Y]
    [MetricSpace Z] [CompleteSpace Z] {q : Y} {o : Z}
    (h : ∀ r : ℝ, ∀ ε > 0, ∃ f : Y → Z, IsPointedApprox r ε q o f) : PointedIsometric q o := by
  have hconv : TendstoPointed (fun _ : ℕ ↦ q) atTop o := fun r ε hε ↦ .of_forall fun _ ↦ h r ε hε
  have hZ : ProperSpace Z := hconv.properSpace (.of_forall fun _ ↦ inferInstance)
  obtain ⟨f, hf⟩ := hconv.exists_maps tendsto_id
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hbdd (y : Y) : ∃ z, Tendsto (fun n ↦ f n y) U (𝓝 z) := by
    have hK : IsCompact (closedBall o (dist y q + 1)) := isCompact_closedBall _ _
    obtain ⟨z, -, hz⟩ := hK.ultrafilter_le_nhds (U.map fun n ↦ f n y) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      filter_upwards [(hf (dist y q) 1 one_pos).filter_mono hU] with n hn
      exact hn.mapsTo_closedBall (mem_closedBall.2 le_rfl))
    exact ⟨z, hz⟩
  choose e he using hbdd
  have hiso : Isometry e := Isometry.of_dist_eq fun y y' ↦ by
    refine tendsto_nhds_unique ((he y).dist (he y')) ?_
    refine tendsto_iff_dist_tendsto_zero.2 (tendsto_order.2 ⟨fun a ha ↦ .of_forall fun _ ↦
      ha.trans_le dist_nonneg, fun a ha ↦ ?_⟩)
    filter_upwards [(hf (max (dist y q) (dist y' q)) (a / 2) (half_pos ha)).filter_mono hU]
      with n hn
    exact (hn.abs_dist_sub_le (mem_closedBall.2 (le_max_left _ _))
      (mem_closedBall.2 (le_max_right _ _))).trans_lt (half_lt_self ha)
  have hq : e q = o := by
    refine tendsto_nhds_unique (he q) (tendsto_nhds_of_eventually_eq ?_)
    exact ((hf 0 1 one_pos).filter_mono hU).mono fun n hn ↦ hn.map_base
  have hsurj : Function.Surjective e := fun z ↦ by
    rw [← mem_range, ← hiso.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    -- points of a compact ball whose images are close to `z` have a limit
    set R := dist z o + 1
    have hex : ∀ᶠ n in atTop, ∃ y, y ∈ closedBall q R ∧ dist (f n y) z ≤ ε / 5 := by
      filter_upwards [hf R (min (ε / 5) 1) (lt_min (by positivity) one_pos)] with n hn
      obtain ⟨y, hy, hyz⟩ := hn.exists_dist_le (y := z)
        (mem_closedBall.2 (by linarith [min_le_right (ε / 5) 1]))
      exact ⟨y, hy, hyz.trans (min_le_left _ _)⟩
    have : Nonempty Y := ⟨q⟩
    choose! y hy using fun n (hn : ∃ y, y ∈ closedBall q R ∧ dist (f n y) z ≤ ε / 5) ↦ hn
    obtain ⟨w, hw, hyw⟩ := (isCompact_closedBall q R).ultrafilter_le_nhds (U.map y) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact (hex.filter_mono hU).mono fun n hn ↦ (hy n hn).1)
    have hlim : Tendsto y U (𝓝 w) := hyw
    have h5 : 0 < ε / 5 := by positivity
    have hev := (hex.filter_mono hU).and (((hf R (ε / 5) h5).filter_mono hU).and
      ((hlim.eventually (closedBall_mem_nhds w h5)).and
        ((he w).eventually (closedBall_mem_nhds (e w) h5))))
    obtain ⟨n, h1, h2, h3, h4⟩ := hev.exists
    obtain ⟨h6, h7⟩ := hy n h1
    refine ⟨e w, mem_range_self w, ?_⟩
    have h8 := h2.dist_le h6 hw
    change dist (y n) w ≤ _ at h3
    change dist (f n w) (e w) ≤ _ at h4
    linarith [dist_triangle4 z (f n (y n)) (f n w) (e w), dist_comm z (f n (y n))]
  exact ⟨IsometryEquiv.mk' e (Function.surjInv hsurj) (Function.surjInv_eq hsurj) hiso, hq⟩

/-! ### Limits -/

/-- In a length space with finite distances, not necessarily separated, there is for every
`t ∈ [0, d(x, y)]` a point at distance `t` from `x` and nearly `d(x, y) - t` from `y`. -/
theorem exists_dist_eq_and_dist_lt {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X] (x y : X)
    {t ε : ℝ} (ht : t ∈ Icc 0 (dist x y)) (hε : 0 < ε) :
    ∃ m, dist x m = t ∧ dist m y < dist x y - t + ε := by
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt (x := x) (y := y)
    (c := ENNReal.ofReal (dist x y + ε)) (by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hc : ContinuousOn (fun s ↦ dist x (γ s)) (Icc 0 1) := by
    have : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
    fun_prop
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one hc
    (show t ∈ Icc (dist x (γ 0)) (dist x (γ 1)) by rwa [hγ.source, hγ.target, dist_self])
  refine ⟨γ s, hst, ?_⟩
  have h := (edist_add_edist_le_eVariationOn (γ := γ) hs).trans_lt hlen
  rw [hγ.source, hγ.target, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
  change dist x (γ s) = t at hst
  linarith

section

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}

/-- Two limits of the same family have approximations between them, on all balls and with
arbitrarily small errors. -/
theorem TendstoPointed.exists_isPointedApprox [l.NeBot] {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {q : Y} {o : Z} (h : TendstoPointed p l q) (h' : TendstoPointed p l o)
    (r : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ f : Y → Z, IsPointedApprox r ε q o f := by
  obtain ⟨i, ⟨f, hf⟩, g, hg⟩ := ((tendstoPointed_iff_exists_symm.1 h r (ε / 3) (by positivity)).and
    (h' (r + ε / 3) (ε / 3) (by positivity))).exists
  exact ⟨g ∘ f, by convert hg.comp hf le_rfl (by positivity) (by positivity) using 1; ring⟩

/-- If `(Y, q)` is a limit and there are approximations `Y → Z`, on all balls and with arbitrarily
small errors, then `(Z, o)` is a limit. -/
theorem TendstoPointed.of_approx_limit {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {q : Y} {o : Z} (h : TendstoPointed p l q)
    (h' : ∀ r : ℝ, ∀ ε > 0, ∃ f : Y → Z, IsPointedApprox r ε q o f) : TendstoPointed p l o := by
  refine tendstoPointed_of_forall_ge 3 0 fun r _ ε hε _ ↦ ?_
  obtain ⟨g, hg⟩ := h' (r + ε) ε hε
  filter_upwards [h r ε hε] with i ⟨f, hf⟩
  exact ⟨g ∘ f, by convert hg.comp hf le_rfl hε.le hε.le using 1; ring⟩

/-- **Uniqueness of the limit.** If the pointed spaces `(X i, p i)` converge to `(Y, q)` and to
`(Z, o)`, where `Y` is proper (closed balls are compact) and `Z` is complete, then there is an
isometry of `Y` onto `Z` that sends `q` to `o` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 8.1.7). -/
theorem TendstoPointed.pointedIsometric [l.NeBot] {Y Z : Type*} [MetricSpace Y] [ProperSpace Y]
    [MetricSpace Z] [CompleteSpace Z] {q : Y} {o : Z} (h : TendstoPointed p l q)
    (h' : TendstoPointed p l o) : PointedIsometric q o :=
  pointedIsometric_of_forall_isPointedApprox fun r _ hε ↦ h.exists_isPointedApprox h' r hε

/-- For a proper limit `(Y, q)`, the complete limits are the complete spaces that are isometric to
it. -/
theorem TendstoPointed.iff_pointedIsometric [l.NeBot] {Y Z : Type*} [MetricSpace Y] [ProperSpace Y]
    [MetricSpace Z] [CompleteSpace Z] {q : Y} {o : Z} (h : TendstoPointed p l q) :
    TendstoPointed p l o ↔ PointedIsometric q o :=
  ⟨h.pointedIsometric, h.congr_limit⟩

/-- **Limits along sequences.** Let the filter have a countable basis. If for every sequence of
parameters that converges along the filter the spaces converge to some proper space, which may
depend on the sequence, then the whole family converges, and the limits are all isometric. -/
theorem exists_tendstoPointed_of_forall_seq.{w} [l.NeBot] [l.IsCountablyGenerated]
    (h : ∀ u : ℕ → ι, Tendsto u atTop l → ∃ (Y : Type w) (_ : MetricSpace Y) (_ : ProperSpace Y)
      (q : Y), TendstoPointed (fun n ↦ p (u n)) atTop q) :
    ∃ (Y : Type w) (_ : MetricSpace Y) (_ : ProperSpace Y) (q : Y), TendstoPointed p l q := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  obtain ⟨Y, _, _, q, hq⟩ := h u hu
  refine ⟨Y, _, ‹_›, q, tendstoPointed_iff_seq.2 fun v hv ↦ ?_⟩
  -- a sequence that contains `u` and `v`
  let w (n : ℕ) : ι := if Even n then u (n / 2) else v (n / 2)
  have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  have hw : Tendsto w atTop l := by
    refine tendsto_def.2 fun s hs ↦ ?_
    filter_upwards [hdiv.eventually (hu hs), hdiv.eventually (hv hs)] with n h1 h2
    by_cases hn : Even n
    · simpa only [w, mem_preimage, ite_eq_left hn] using h1
    · simpa only [w, mem_preimage, ite_eq_right hn] using h2
  obtain ⟨Z, _, _, o, ho⟩ := h w hw
  have h1 : TendstoPointed (fun n ↦ p (u n)) atTop o := by
    have hφ : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n by omega) tendsto_id
    have h2 (n : ℕ) : w (2 * n) = u n := by simp [w]
    refine (ho.comp hφ).congr (.of_forall fun n ↦ ?_)
    rw [h2]
    exact .refl _
  have h2 : TendstoPointed (fun n ↦ p (v n)) atTop o := by
    have hφ : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n + 1 by omega) tendsto_id
    have h2 (n : ℕ) : w (2 * n + 1) = v n := by
      have h3 : (2 * n + 1) / 2 = n := by omega
      have h4 : ¬ Even (2 * n + 1) := by simp
      simp only [w, h3, ite_eq_right h4]
    refine (ho.comp hφ).congr (.of_forall fun n ↦ ?_)
    rw [h2]
    exact .refl _
  exact h2.congr_limit (h1.pointedIsometric hq)

/-- **The completion of a limit is a limit**, and conversely. -/
theorem tendstoPointed_completion_iff {Y : Type*} [PseudoMetricSpace Y] {q : Y} :
    TendstoPointed p l (q : UniformSpace.Completion Y) ↔ TendstoPointed p l q := by
  have h0 (r : ℝ) (ε : ℝ) (hε : 0 < ε) :
      IsPointedApprox r ε q (q : UniformSpace.Completion Y) (↑) := by
    have h : IsApproxIsometry (ε / 2) ((↑) : Y → UniformSpace.Completion Y) := by
      refine ⟨fun x x' ↦ ?_, fun y ↦ ?_⟩
      · rw [UniformSpace.Completion.dist_eq, sub_self, abs_zero]
        positivity
      · obtain ⟨x, hx⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt y (half_pos hε)
        exact ⟨x, by rw [dist_comm]; exact hx.le⟩
    convert h.isPointedApprox (p := q) rfl r using 1
    ring
  refine ⟨fun h ↦ h.of_approx_limit fun r ε hε ↦ ?_, fun h ↦ h.of_approx_limit fun r ε hε ↦
    ⟨_, h0 r ε hε⟩⟩
  obtain ⟨g, hg, -⟩ := (h0 (max r 0 + ε / 6) (ε / 6) (by positivity)).exists_inverse
    (by positivity) (by positivity)
  exact ⟨g, hg.mono (by linarith [le_max_left r 0]) (by linarith) (by positivity)⟩

/-- **Complete limits of length spaces are length spaces** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 8.1.9). It suffices that the spaces `X i` are length
spaces for `i` in a set that meets every set of the filter. -/
theorem TendstoPointed.isLengthSpace {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {q : Y}
    (h : TendstoPointed p l q) (hX : ∃ᶠ i in l, IsLengthSpace (X i)) : IsLengthSpace Y := by
  refine isLengthSpace_of_exists_approx_midpoint fun y z ε hε ↦ ?_
  set D := dist y q + dist z q
  have hy0 : 0 ≤ dist y q := dist_nonneg
  have hz0 : 0 ≤ dist z q := dist_nonneg
  have hδ : 0 < min (ε / 6) 1 := lt_min (by positivity) one_pos
  obtain ⟨i, hi, f, hf⟩ := (hX.and_eventually (h (3 * D + 20) _ hδ)).exists
  have h1 := min_le_left (ε / 6) 1
  have h2 := min_le_right (ε / 6) 1
  set δ := min (ε / 6) 1
  obtain ⟨y', hy', hyy, hyp⟩ := hf.exists_dist_le_of_mem (y := y)
    (mem_closedBall.2 (by simp only [D]; linarith))
  obtain ⟨z', hz', hzz, hzp⟩ := hf.exists_dist_le_of_mem (y := z)
    (mem_closedBall.2 (by simp only [D]; linarith))
  have h3 : dist y' z' ≤ dist y z + 3 * δ := by
    linarith [hf.dist_le' hy' hz', dist_triangle4 (f y') y z (f z'), dist_comm z (f z')]
  obtain ⟨m, hm1, hm2⟩ := exists_dist_eq_and_dist_lt y' z' (t := dist y' z' / 2)
    ⟨by positivity, half_le_self dist_nonneg⟩ hδ
  have hm : m ∈ closedBall (p i) (3 * D + 20) := by
    rw [mem_closedBall]
    simp only [D]
    linarith [dist_triangle_left m (p i) y', dist_triangle_right y z q]
  refine ⟨f m, ?_, ?_⟩
  · linarith [dist_triangle_left y (f m) (f y'), hf.dist_le hy' hm]
  · linarith [dist_triangle (f m) (f z') z, hf.dist_le hm hz']

/-- **Complete limits of proper length spaces are proper geodesic spaces.** -/
theorem TendstoPointed.isGeodesicSpace {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {q : Y}
    (h : TendstoPointed p l q) (hX : ∃ᶠ i in l, IsLengthSpace (X i) ∧ ProperSpace (X i)) :
    IsGeodesicSpace Y :=
  have := h.isLengthSpace (hX.mono fun _ hi ↦ hi.1)
  have := h.properSpace (hX.mono fun _ hi ↦ hi.2)
  isGeodesicSpace_of_completeSpace

end

end TopComb.PointedConvergence
