module

public import TopComb.AlexandrovVolume.Homothety
public import TopComb.AlexandrovVolume.LocalLipschitz
import TopComb.AlexandrovSpaces.Conditions
import TopComb.LengthSpaces.HopfRinow

/-!
# The Hausdorff dimension of spaces of curvature bounded below

All nonempty open subsets of a space of curvature bounded below have the same Hausdorff dimension
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.6.1). The
dimension may be infinite, and nothing is said about it being an integer.

* `IsAlexandrov.dimH_eq`: for an Alexandrov space, that is, with the comparison for all triangles.
  The space need not be locally compact (Remark 10.6.4 there).
* `dimH_eq_of_curvatureGE`: for a complete locally compact length space with curvature at least `κ`,
  where the comparison is only required near each point. The proof does not use the globalization
  theorem: the dimension of small balls is locally constant.
* `dimH_eq_of_isOpen`: for a connected second countable space in which every point has a
  neighbourhood with some lower curvature bound; `dimH_eq_of_isCompact_closure` for precompact
  open sets, without a hypothesis of completeness.

The bounds behind these results are also stated for measures: `IsAlexandrov.measure_closedBall_le`
compares the Hausdorff measures of two concentric balls with a constant that is not optimal; for the
optimal constant see `TopComb.AlexandrovVolume.BishopGromov`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces MeasureTheory Measure
open scoped Topology ENNReal

namespace TopComb.AlexandrovVolume

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- The Hausdorff dimension of a set `s` is at most that of a set `t` if there is a map from `s` to
`t` with `dist x y ≤ K * dist (f x) (f y)`. -/
theorem dimH_le_of_dist_le {Y : Type*} [MetricSpace Y] {s : Set X} {t : Set Y} {f : X → Y} {K : ℝ}
    (hK : 0 < K) (hst : MapsTo f s t)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (f x) (f y)) : dimH s ≤ dimH t := by
  refine (dimH_le_of_locally_antilipschitz (K := K.toNNReal) (f := f) (Real.toNNReal_pos.2 hK).ne'
    one_pos fun x hx y hy _ => ?_).trans (dimH_mono hst.image_subset)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal, ← ENNReal.ofReal_mul hK.le]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-! ### Alexandrov spaces -/

section Global

variable [h : IsAlexandrov κ X]

include h in
/-- Two concentric balls of an Alexandrov space have the same Hausdorff dimension. -/
private theorem dimH_ball_le (p : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    dimH (Metric.ball p R) ≤ dimH (Metric.ball p r) := by
  have hκ : min κ 0 ≤ 0 := min_le_right _ _
  have h' : IsAlexandrov (min κ 0) X := h.anti_curvature (min_le_left _ _)
  have := h.isGeodesicSpace
  have hR := hr.trans_le hrR
  have hbd (t : ℝ) : √(min κ 0) * t < π := by
    rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos
  have hl : r / R ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hR).2 hrR⟩
  obtain ⟨f, hf⟩ := exists_isHomothetyToward p hl
  have hs := sn_pos hR (hbd R)
  have hs' := sn_pos hr (hbd r)
  have hm := hf.mapsTo_ball (by positivity) R
  rw [div_mul_cancel₀ _ hR.ne'] at hm
  refine dimH_le_of_dist_le (div_pos hs hs') hm fun x hx y hy => ?_
  have := hf.mul_dist_le hκ hl hR (Metric.ball_subset_closedBall hx)
    (Metric.ball_subset_closedBall hy)
  rw [div_mul_cancel₀ _ hR.ne', div_mul_eq_mul_div, div_le_iff₀ hs] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hs']
  linarith

include h in
variable (κ) in
/-- **Dimensional homogeneity.** All nonempty open subsets of an Alexandrov space have the Hausdorff
dimension of the whole space. Local compactness is not needed. (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 10.6.1, Remark 10.6.4 and Corollary 10.6.5.) -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.dimH_eq {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) : dimH U = dimH (univ : Set X) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p hp
  refine (dimH_mono (subset_univ U)).antisymm ?_
  rw [← Metric.iUnion_ball_nat p, dimH_iUnion]
  refine iSup_le fun n => le_trans ?_ (dimH_mono hrU)
  rcases le_total r n with hn | hn
  · exact dimH_ball_le (κ := κ) p hr hn
  · exact dimH_mono (Metric.ball_subset_ball hn)

include h in
variable (κ) in
/-- The Hausdorff dimension of a set with an interior point is that of the space. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.dimH_of_nonempty_interior {s : Set X}
    (hs : (interior s).Nonempty) : dimH s = dimH (univ : Set X) :=
  (dimH_mono (subset_univ s)).antisymm
    ((h.dimH_eq κ isOpen_interior hs).ge.trans (dimH_mono interior_subset))

/-- **Growth of the volume, with a constant that is not optimal.** In an Alexandrov space of
curvature at least `κ ≤ 0` the `n`-dimensional Hausdorff measure of the ball of radius `R` is at
most `(sn R / sn r) ^ n` times that of the concentric ball of radius `r ≤ R`. (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, p. 372; for `κ = 0` this is Theorem 10.6.6.) -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_closedBall_le [MeasurableSpace X]
    [BorelSpace X] (hκ : κ ≤ 0) (n : ℕ) (p : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μHE[n] (Metric.closedBall p R) ≤
      ENNReal.ofReal ((curvatureSine κ R / curvatureSine κ r) ^ n) *
        μHE[n] (Metric.closedBall p r) := by
  have := h.isGeodesicSpace
  have hR := hr.trans_le hrR
  have hbd (t : ℝ) : √κ * t < π := by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos
  have hl : r / R ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hR).2 hrR⟩
  obtain ⟨f, hf⟩ := exists_isHomothetyToward p hl
  have hs := sn_pos hR (hbd R)
  have hs' := sn_pos hr (hbd r)
  refine euclideanHausdorffMeasure_le_of_locally_dist_le n (div_pos hs hs') one_pos (f := f)
    (fun x hx => ?_) fun x hx y hy _ => ?_
  · rw [Metric.mem_closedBall'] at *
    rw [hf.dist_center, div_mul_eq_mul_div, div_le_iff₀ hR]
    exact mul_le_mul_of_nonneg_left hx hr.le
  · have := hf.mul_dist_le hκ hl hR hx hy
    rw [div_mul_cancel₀ _ hR.ne', div_mul_eq_mul_div, div_le_iff₀ hs] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hs']
    linarith

end Global

/-! ### Local curvature bounds -/

section Local

/-- Near a point with a lower curvature bound all nonempty open sets have the same dimension. -/
private theorem exists_ball_forall_dimH_eq (c : X) (h : ∃ κ, ∃ U ∈ 𝓝 c, IsCBBOn κ U) :
    ∃ ρ > 0, ∀ V ⊆ Metric.ball c ρ, IsOpen V → V.Nonempty → dimH V = dimH (Metric.ball c ρ) := by
  obtain ⟨κ, U, hU, h⟩ := h
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r₂, hr₂, H⟩ := exists_ball_perimeter_lt κ c
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ :=
    ⟨min r₁ r₂, lt_min hr₁ hr₂, min_le_left _ _, min_le_right _ _⟩
  have hκ : min κ 0 ≤ 0 := min_le_right _ _
  have h' : IsCBBOn (min κ 0) (Metric.ball c r) :=
    (h.mono ((Metric.ball_subset_ball hr1).trans hr₁U)).anti_curvature (min_le_left _ _)
      fun x hx y hy z hz => H x (Metric.ball_subset_ball hr2 hx) y (Metric.ball_subset_ball hr2 hy)
        z (Metric.ball_subset_ball hr2 hz)
  clear h hr₁U H
  have hbd (t : ℝ) : √(min κ 0) * t < π := by
    rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos
  refine ⟨r / 3, by positivity, fun V hVs hV ⟨q, hq⟩ => (dimH_mono hVs).antisymm ?_⟩
  obtain ⟨t, ht, htV⟩ := Metric.isOpen_iff.1 hV q hq
  refine le_trans ?_ (dimH_mono htV)
  have hqc := Metric.mem_ball.1 (hVs hq)
  -- All points of the small ball have distance less than `R` from `q`.
  obtain ⟨R, hR, hRr, htR⟩ : ∃ R > 0, 2 * r / 3 ≤ R ∧ t ≤ R :=
    ⟨max (2 * r / 3) t, by positivity, le_max_left _ _, le_max_right _ _⟩
  have hd {x : X} (hx : x ∈ Metric.ball c (r / 3)) : dist q x < 2 * r / 3 := by
    have := dist_triangle_right q x c
    have := Metric.mem_ball.1 hx
    linarith
  have hl : t / R ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hR).2 htR⟩
  have hsub : Metric.ball c (r / 3) ⊆ Metric.ball c r := Metric.ball_subset_ball (by linarith)
  have hex (x : X) : ∃ x', x ∈ Metric.ball c (r / 3) →
      dist q x' = t / R * dist q x ∧ dist x' x = (1 - t / R) * dist q x := by
    by_cases hx : x ∈ Metric.ball c (r / 3)
    · obtain ⟨γ, hγ⟩ := h'.exists_isGeodesicSegment (hsub (hVs hq)) (hsub hx) (hbd _)
      obtain ⟨x', h1, h2⟩ := hγ.exists_dist_eq_and_dist_eq_sub (r := t / R * dist q x)
        (mul_nonneg hl.1 dist_nonneg) (mul_le_of_le_one_left dist_nonneg hl.2)
      exact ⟨x', fun _ => ⟨h1, by rw [h2]; ring⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose f hf using hex
  have hs := sn_pos hR (hbd R)
  have hs' := sn_pos ht (hbd t)
  refine dimH_le_of_dist_le (div_pos hs hs') (f := f) (fun x hx => ?_) fun x hx y hy => ?_
  · rw [Metric.mem_ball', (hf x hx).1, div_mul_eq_mul_div, div_lt_iff₀ hR]
    exact mul_lt_mul_of_pos_left ((hd hx).trans_le hRr) ht
  · have hx' : f x ∈ Metric.ball c r := by
      have h1 := dist_triangle (f x) q c
      have h2 : dist (f x) q ≤ dist q x := by
        rw [dist_comm, (hf x hx).1]; exact mul_le_of_le_one_left dist_nonneg hl.2
      rw [Metric.mem_ball]
      linarith [hd hx]
    have := h'.mul_dist_le hκ hl hR (hsub (hVs hq)) (hsub hx) (hsub hy) hx'
      ((hd hx).le.trans hRr) ((hd hy).le.trans hRr) (hf x hx).1 (hf x hx).2 (hf y hy).1 (hf y hy).2
    rw [div_mul_cancel₀ _ hR.ne', div_mul_eq_mul_div, div_le_iff₀ hs] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hs']
    linarith

/-- In a connected space with local lower curvature bounds there is one number `D` such that every
point has a neighbourhood in which all nonempty open sets have dimension `D`. -/
private theorem exists_dimH [PreconnectedSpace X]
    (h : ∀ c : X, ∃ κ, ∃ U ∈ 𝓝 c, IsCBBOn κ U) :
    ∃ D : ℝ≥0∞, ∀ c : X, ∃ ρ > 0, ∀ V ⊆ Metric.ball c ρ, IsOpen V → V.Nonempty → dimH V = D := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun c => (hX.false c).elim⟩
  choose ρ hρ H using fun c => exists_ball_forall_dimH_eq c (h c)
  have hloc : IsLocallyConstant fun c => dimH (Metric.ball c (ρ c)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro c
    filter_upwards [Metric.ball_mem_nhds c (hρ c)] with q hq
    have hV : IsOpen (Metric.ball q (ρ q) ∩ Metric.ball c (ρ c)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hne : (Metric.ball q (ρ q) ∩ Metric.ball c (ρ c)).Nonempty :=
      ⟨q, Metric.mem_ball_self (hρ q), hq⟩
    rw [← H c _ inter_subset_right hV hne, ← H q _ inter_subset_left hV hne]
  refine ⟨dimH (Metric.ball x₀ (ρ x₀)), fun c => ⟨ρ c, hρ c, fun V hV hVo hne => ?_⟩⟩
  rw [H c V hV hVo hne]
  exact hloc.apply_eq_of_preconnectedSpace c x₀

private theorem le_dimH_of_isOpen {D : ℝ≥0∞} (h : ∀ c : X, ∃ ρ > 0, ∀ V ⊆ Metric.ball c ρ,
    IsOpen V → V.Nonempty → dimH V = D) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    D ≤ dimH U := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ρ, hρ, H⟩ := h p
  rw [← H (U ∩ Metric.ball p ρ) inter_subset_right (hU.inter Metric.isOpen_ball)
    ⟨p, hp, Metric.mem_ball_self hρ⟩]
  exact dimH_mono inter_subset_left

/-- **Dimensional homogeneity for local bounds.** In a connected second countable metric space in
which every point has a neighbourhood with a lower curvature bound, every nonempty open set has the
Hausdorff dimension of the space. The bounds may depend on the point. -/
theorem dimH_eq_of_isOpen [PreconnectedSpace X] [SecondCountableTopology X]
    (h : ∀ c : X, ∃ κ, ∃ U ∈ 𝓝 c, IsCBBOn κ U) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    dimH U = dimH (univ : Set X) := by
  obtain ⟨D, hD⟩ := exists_dimH h
  refine (dimH_mono (subset_univ U)).antisymm (le_trans ?_ (le_dimH_of_isOpen hD hU hne))
  choose ρ hρ H using hD
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    fun c => Metric.ball_mem_nhds c (hρ c)
  rw [← hcov, dimH_bUnion hs]
  exact iSup₂_le fun c _ =>
    (H c _ subset_rfl Metric.isOpen_ball ⟨c, Metric.mem_ball_self (hρ c)⟩).le

/-- In a connected metric space in which every point has a neighbourhood with a lower curvature
bound, any two nonempty open sets with compact closure have the same Hausdorff dimension. (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.6.3.) -/
theorem dimH_eq_of_isCompact_closure [PreconnectedSpace X]
    (h : ∀ c : X, ∃ κ, ∃ U ∈ 𝓝 c, IsCBBOn κ U) {U V : Set X} (hU : IsOpen U) (hneU : U.Nonempty)
    (hcU : IsCompact (closure U)) (hV : IsOpen V) (hneV : V.Nonempty)
    (hcV : IsCompact (closure V)) : dimH U = dimH V := by
  obtain ⟨D, hD⟩ := exists_dimH h
  have key {W : Set X} (hW : IsOpen W) (hne : W.Nonempty) (hc : IsCompact (closure W)) :
      dimH W = D := by
    refine le_antisymm ?_ (le_dimH_of_isOpen hD hW hne)
    choose ρ hρ H using hD
    obtain ⟨s, hs⟩ := hc.elim_nhds_subcover (fun c => Metric.ball c (ρ c))
      fun c _ => Metric.ball_mem_nhds c (hρ c)
    refine (dimH_mono (subset_closure.trans hs.2)).trans ?_
    rw [← Finset.set_biUnion_coe, dimH_bUnion s.countable_toSet]
    exact iSup₂_le fun c _ =>
      (H c _ subset_rfl Metric.isOpen_ball ⟨c, Metric.mem_ball_self (hρ c)⟩).le
  rw [key hU hneU hcU, key hV hneV hcV]

variable (κ) in
/-- **Dimensional homogeneity.** Let `X` be a complete locally compact length space of curvature at
least `κ`, in the local sense: every point has a neighbourhood in which the comparison holds. Then
all nonempty open sets have the same Hausdorff dimension, that of `X`. (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.6.1.) -/
theorem dimH_eq_of_curvatureGE [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X]
    [CurvatureGE κ X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    dimH U = dimH (univ : Set X) := by
  have : ProperSpace X := properSpace_of_completeSpace
  have : Nonempty X := hne.nonempty
  have := IsLengthSpace.pathConnectedSpace (X := X)
  exact dimH_eq_of_isOpen (fun c => ⟨κ, CurvatureGE.exists_isCBBOn c⟩) hU hne

end Local

end TopComb.AlexandrovVolume
