module

public import TopComb.MetricConvergence.FiniteSpaces

/-!
# Convergence by finite nets

Two metric spaces are `(ε, δ)`-approximations of each other if they have finite `ε`-nets, with the
same number of points, whose corresponding distances differ by less than `δ` (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Definition 7.4.10). Compact spaces are close in the
Gromov–Hausdorff distance if and only if they are `ε`-approximations of each other for a small `ε`,
and they converge if and only if finite nets in them converge.

## Main results

* `NetApproximation.correspondenceEGHDist_lt`: an `(ε, δ)`-approximation has distance less than
  `2ε + δ`.
* `netApproximation_of_correspondenceEGHDist_lt`: if `d_GH(X, Y) < ε`, then `X` and `Y` are
  `(5ε, 5ε)`-approximations of each other.
* `tendsto_iff_forall_netApproximation`: convergence by approximations.
* `tendsto_of_nets`, `exists_nets_of_tendsto`, `tendsto_iff_forall_exists_nets`: compact spaces
  `X n` converge to a compact space `Y` if and only if for every `ε > 0` there are a finite `ε`-net
  of `Y` and `ε`-nets of the spaces `X n` that converge to it; for large `n` the nets can be chosen
  with the same number of points.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

/-- **`(ε, δ)`-approximations.** The spaces `X` and `Y` have finite families of `N` points `x i`,
`y i` such that every point of `X` is at distance at most `ε` from some `x i`, every point of `Y` is
at distance at most `ε` from some `y i`, and `|d(x i, x j) - d(y i, y j)| < δ` for all `i`, `j`
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 7.4.10). -/
def NetApproximation (ε δ : ℝ) (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Prop :=
  ∃ (N : ℕ) (x : Fin N → X) (y : Fin N → Y), (∀ p, ∃ i, dist (x i) p ≤ ε) ∧
    (∀ q, ∃ i, dist (y i) q ≤ ε) ∧ ∀ i j, |dist (x i) (x j) - dist (y i) (y j)| < δ

section Pseudo

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε δ : ℝ}

theorem NetApproximation.symm (h : NetApproximation ε δ X Y) : NetApproximation ε δ Y X :=
  let ⟨N, x, y, hx, hy, hxy⟩ := h
  ⟨N, y, x, hy, hx, fun i j ↦ by rw [abs_sub_comm]; exact hxy i j⟩

/-- An `(ε, δ)`-approximation has Gromov–Hausdorff distance less than `2ε + δ` (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Proposition 7.4.11 (1)). -/
theorem NetApproximation.correspondenceEGHDist_lt (h : NetApproximation ε δ X Y) (hε : 0 < ε)
    (hδ : 0 < δ) : correspondenceEGHDist X Y < ENNReal.ofReal (2 * ε + δ) := by
  obtain ⟨N, x, y, hx, hy, hxy⟩ := h
  refine lt_of_le_of_lt (Metric.IsCorrespondence.correspondenceEGHDist_le (r := 2 * ε + δ / 2)
    (R := {p | ∃ i, dist (x i) p.1 ≤ ε ∧ dist (y i) p.2 ≤ ε}) ⟨fun p ↦ ?_, fun q ↦ ?_⟩
    (by positivity) ?_) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  · obtain ⟨i, hi⟩ := hx p
    exact ⟨y i, i, hi, by simpa using hε.le⟩
  · obtain ⟨i, hi⟩ := hy q
    exact ⟨x i, i, by simpa using hε.le, hi⟩
  · rintro p ⟨i, hi1, hi2⟩ q ⟨j, hj1, hj2⟩
    have h1 := abs_lt.1 (hxy i j)
    have h2 := abs_le.1 (_root_.abs_dist_sub_le (x i) p.1 (x j))
    have h3 := abs_le.1 (_root_.abs_dist_sub_le (x j) q.1 p.1)
    have h4 := abs_le.1 (_root_.abs_dist_sub_le (y i) p.2 (y j))
    have h5 := abs_le.1 (_root_.abs_dist_sub_le (y j) q.2 p.2)
    rw [dist_comm (x j) p.1, dist_comm q.1] at h3
    rw [dist_comm (y j) p.2, dist_comm q.2] at h5
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A totally bounded space has a finite family of points such that every point is at distance at
most `ε` from one of them. -/
theorem exists_fin_net (hX : TotallyBounded (univ : Set X)) (hε : 0 < ε) :
    ∃ (N : ℕ) (x : Fin N → X), ∀ p, ∃ i, dist (x i) p ≤ ε := by
  obtain ⟨t, ht, hcov⟩ := totallyBounded_iff.1 hX ε hε
  have : Finite t := ht.to_subtype
  let e := Finite.equivFin t
  refine ⟨Nat.card t, fun i ↦ e.symm i, fun p ↦ ?_⟩
  obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (hcov (mem_univ p))
  exact ⟨e ⟨z, hz⟩, by
    simp only [Equiv.symm_apply_apply]
    rw [dist_comm]
    exact (mem_ball.1 hpz).le⟩

/-- If `d_GH(X, Y) < ε` and `X` is totally bounded, for instance compact, then `X` and `Y` are
`(5ε, 5ε)`-approximations of each other (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), Proposition 7.4.11 (2)). -/
theorem netApproximation_of_correspondenceEGHDist_lt (hX : TotallyBounded (univ : Set X))
    (h : correspondenceEGHDist X Y < ENNReal.ofReal ε) :
    NetApproximation (5 * ε) (5 * ε) X Y := by
  have hε : 0 < ε := ENNReal.ofReal_pos.1 h.bot_lt
  obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt h
  obtain ⟨N, x, hx⟩ := exists_fin_net hX hε
  refine ⟨N, x, f ∘ x, fun p ↦ (hx p).imp fun i hi ↦ by linarith, fun q ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hf.exists_dist_le q
    obtain ⟨i, hi⟩ := hx p
    refine ⟨i, ?_⟩
    simp only [Function.comp]
    linarith [dist_triangle (f (x i)) (f p) q, hf.dist_le (x i) p]
  · rw [abs_sub_comm]
    exact (hf.abs_dist_sub_le _ _).trans_lt (by linarith)

end Pseudo

/-- **Convergence by approximations**: spaces converge to a compact space `Y` if and only if for
every `ε > 0` they are eventually `ε`-approximations of `Y` (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry* (2001), Section 7.4.1). -/
theorem tendsto_iff_forall_netApproximation {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y]
    (hY : TotallyBounded (univ : Set Y)) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ i in l, NetApproximation ε ε (X i) Y := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  · filter_upwards [h.eventually_lt_const (u := ENNReal.ofReal (ε / 5)) (by positivity)] with i hi
    rw [correspondenceEGHDist_comm] at hi
    have := (netApproximation_of_correspondenceEGHDist_lt hY hi).symm
    rwa [mul_div_cancel₀ ε (by norm_num)] at this
  · obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hr0' : 0 < (r : ℝ) := by simpa using hr0
    filter_upwards [h (r / 3) (by positivity)] with i hi
    refine (hi.correspondenceEGHDist_lt (by positivity) (by positivity)).le.trans ?_
    rw [show 2 * ((r : ℝ) / 3) + r / 3 = r by ring, ENNReal.ofReal_coe_nnreal]
    exact hr.le

/-! ### Convergence of nets -/

section Nets

/-- A set such that every point is at distance at most `ε` from it has Gromov–Hausdorff distance at
most `ε` from the space (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Example 7.3.11). -/
theorem correspondenceEGHDist_subtype_le {X : Type*} [PseudoMetricSpace X] {S : Set X} {ε : ℝ}
    (hε : 0 ≤ ε) (hS : ∀ x, ∃ y ∈ S, dist y x ≤ ε) :
    correspondenceEGHDist S X ≤ ENNReal.ofReal ε := by
  have h : IsCover ε.toNNReal univ S := by
    rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal ε hε]
    refine fun x _ ↦ ?_
    obtain ⟨y, hy, hd⟩ := hS x
    exact mem_iUnion₂.2 ⟨y, hy, by rwa [mem_closedBall']⟩
  exact h.correspondenceEGHDist_subtype_le

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)] {Y : Type*}
  [MetricSpace Y]

/-- If for every `ε > 0` there are `ε`-nets of the spaces `X i` that converge to an `ε`-net of `Y`,
then `X i` converges to `Y`. -/
theorem tendsto_of_nets (h : ∀ ε > 0, ∃ (S : Set Y) (T : ∀ i, Set (X i)),
      (∀ y, ∃ z ∈ S, dist z y ≤ ε) ∧ (∀ᶠ i in l, ∀ x, ∃ z ∈ T i, dist z x ≤ ε) ∧
        Tendsto (fun i ↦ correspondenceEGHDist (T i) S) l (𝓝 0)) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr0' : 0 < (r : ℝ) := by simpa using hr0
  obtain ⟨S, T, hS, hT, hST⟩ := h (r / 3) (by positivity)
  filter_upwards [hT, hST.eventually_le_const (u := ENNReal.ofReal (r / 3)) (by positivity)]
    with i h1 h2
  have h3 := correspondenceEGHDist_subtype_le (by positivity) hS
  have h4 := correspondenceEGHDist_subtype_le (by positivity) h1
  rw [correspondenceEGHDist_comm] at h4
  refine le_trans ?_ hr.le
  calc correspondenceEGHDist (X i) Y
      ≤ correspondenceEGHDist (X i) (T i) + correspondenceEGHDist (T i) Y :=
        correspondenceEGHDist_triangle _ _ _
    _ ≤ correspondenceEGHDist (X i) (T i) +
          (correspondenceEGHDist (T i) S + correspondenceEGHDist S Y) := by
        gcongr
        exact correspondenceEGHDist_triangle _ _ _
    _ ≤ ENNReal.ofReal (r / 3) + (ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3)) := by gcongr
    _ = r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
        congr 1
        ring

/-- **Finite subsets of the limit are limits of finite subsets.** Let `X n` converge to `Y` and let
`S` be a finite `δ`-dense subset of `Y`. For every `ε > δ` there are `ε`-dense sets `T n ⊆ X n` that
converge to `S` and that have as many points as `S` for all large `n`. -/
theorem exists_nets_of_tendsto {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) {S : Set Y} (hS : S.Finite)
    {δ ε : ℝ} (hδ : ∀ y, ∃ z ∈ S, dist z y ≤ δ) (hε : δ < ε) (hε0 : 0 ≤ ε) :
    ∃ T : ∀ n, Set (X n), (∀ n x, ∃ z ∈ T n, dist z x ≤ ε) ∧
      Tendsto (fun n ↦ correspondenceEGHDist (T n) S) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, (T n).Finite ∧ (T n).ncard = S.ncard := by
  obtain ⟨η, hη, hf⟩ := tendsto_correspondenceEGHDist_atTop_iff.1 h
  have hη' : Tendsto (fun n ↦ |3 * η n|) atTop (𝓝 0) := by simpa using (hη.const_mul 3).abs
  have : Finite S := hS.to_subtype
  obtain ⟨r, hr, hSr⟩ := exists_pos_le_dist_of_finite S
  -- the good indices, and the properties of the image of `S` for these
  have key (n : ℕ) : ∃ T : Set (X n), (∀ x, ∃ z ∈ T, dist z x ≤ ε) ∧
      ((∃ f : X n → Y, IsApproxIsometry (η n) f) → |3 * η n| < min r ((ε - δ) / 2) →
        correspondenceEGHDist T S ≤ ENNReal.ofReal (3 / 2 * |3 * η n|) ∧
          T.Finite ∧ T.ncard = S.ncard) := by
    by_cases hn : (∃ f : X n → Y, IsApproxIsometry (η n) f) ∧ |3 * η n| < min r ((ε - δ) / 2)
    · obtain ⟨⟨f, hf⟩, hlt⟩ := hn
      obtain ⟨g, hg, -⟩ := hf.exists_approxInverse
      replace hg := hg.mono (le_abs_self _)
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
      have hinj : InjOn g S := fun y hy y' hy' hgy ↦ by
        by_contra hne
        have h3 := hg.dist_le' y y'
        rw [hgy, dist_self, zero_add] at h3
        exact (h1.trans_le (hSr ⟨y, hy⟩ ⟨y', hy'⟩ fun h ↦ hne (congrArg Subtype.val h))).not_ge h3
      refine ⟨g '' S, fun x ↦ ?_, fun _ _ ↦ ⟨?_, hS.image g, hinj.ncard_image⟩⟩
      · obtain ⟨z, hz, hd⟩ := hg.exists_mem_dist_le hδ x
        exact ⟨z, hz, by linarith⟩
      · rw [correspondenceEGHDist_comm]
        exact (hg.imageFactorization (abs_nonneg _) S).correspondenceEGHDist_le
    · exact ⟨univ, fun x ↦ ⟨x, mem_univ x, by simpa using hε0⟩, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hn⟩
  choose T hT hT' using key
  have hgood := hf.and (hη'.eventually_lt_const (u := min r ((ε - δ) / 2))
    (lt_min hr (half_pos (sub_pos.2 hε))))
  refine ⟨T, hT, ?_, hgood.mono fun n hn ↦ (hT' n hn.1 hn.2).2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun n ↦ ENNReal.ofReal (3 / 2 * |3 * η n|)) ?_ (.of_forall fun _ ↦ zero_le)
    (hgood.mono fun n hn ↦ (hT' n hn.1 hn.2).1)
  simpa using ENNReal.tendsto_ofReal (hη'.const_mul (3 / 2))

/-- **Convergence by finite nets.** The spaces `X n` converge to a compact space `Y` if and only if
for every `ε > 0` there are a finite `ε`-net `S` of `Y` and `ε`-nets `T n` of the spaces `X n` that
converge to `S`. The nets can be chosen such that `T n` has as many points as `S` for all large `n`,
see `exists_nets_of_tendsto` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Proposition 7.4.12). -/
theorem tendsto_iff_forall_exists_nets {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (hY : TotallyBounded (univ : Set Y)) :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ↔
      ∀ ε > 0, ∃ (S : Set Y) (T : ∀ n, Set (X n)), S.Finite ∧ (∀ y, ∃ z ∈ S, dist z y ≤ ε) ∧
        (∀ n x, ∃ z ∈ T n, dist z x ≤ ε) ∧
          Tendsto (fun n ↦ correspondenceEGHDist (T n) S) atTop (𝓝 0) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ tendsto_of_nets fun ε hε ↦ ?_⟩
  · obtain ⟨N, y, hy⟩ := exists_fin_net hY (half_pos hε)
    have hd (p : Y) : ∃ z ∈ range y, dist z p ≤ ε / 2 := let ⟨i, hi⟩ := hy p; ⟨_, ⟨i, rfl⟩, hi⟩
    obtain ⟨T, h1, h2, -⟩ := exists_nets_of_tendsto h (finite_range y) hd (half_lt_self hε) hε.le
    exact ⟨range y, T, finite_range y, fun p ↦ (hd p).imp fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩,
      h1, h2⟩
  · obtain ⟨S, T, -, h1, h2, h3⟩ := h ε hε
    exact ⟨S, T, h1, .of_forall h2, h3⟩

end Nets

end TopComb.MetricConvergence
