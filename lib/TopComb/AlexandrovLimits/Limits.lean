module

public import TopComb.AlexandrovLimits.Quadruples
public import TopComb.LengthSpaceLimits.Limits
public import TopComb.PointedConvergence.Limits
public import TopComb.PointedConvergence.Nets
public import TopComb.MetricConvergence.Precompactness
import TopComb.Globalization.Toponogov
import TopComb.LengthSpaces.HopfRinow
import TopComb.PointedConvergence.Balls

/-!
# Limits of Alexandrov spaces

**Limits of Alexandrov spaces of curvature at least `κ` are Alexandrov spaces of curvature at least
`κ`**, for Gromov–Hausdorff limits and for limits of pointed spaces (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.7.1). The spaces `X i` form a family
along any filter, and their curvature bounds `k i` may vary and converge to `κ`. The limit is
assumed to be complete, because only complete limits are unique.

## Main results

* `isAlexandrov_of_tendsto`: Gromov–Hausdorff limits that are locally compact;
  `compactSpace_and_isAlexandrov_of_tendsto`: limits of compact Alexandrov spaces.
* `isAlexandrov_of_tendstoPointed`: pointed limits of proper Alexandrov spaces.
* `isLengthSpace_and_quadrupleOn_of_tendsto`, `isLengthSpace_and_quadrupleOn_of_tendstoPointed`: the
  statement for spaces that need not be locally compact. The limit is a complete length space with
  the quadruple condition.
* `curvatureGE_of_tendsto`, `curvatureGE_of_tendstoPointed`: the statement for the local definition
  of the curvature bound. The one-dimensional spaces of diameter greater than `π / √κ`, which are
  not Alexandrov spaces, are included.
* `isClosed_setOf_isAlexandrov`: the Alexandrov spaces of curvature at least `κ` form a closed
  subset of the Gromov–Hausdorff space.
-/

@[expose] public section

open Real Set Filter Metric TauCeti GromovHausdorff TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.MetricConvergence TopComb.PointedConvergence TopComb.LengthSpaceLimits
open scoped Topology

namespace TopComb.AlexandrovLimits

universe u

variable {ι : Type*} {l : Filter ι} {X : ι → Type u} {κ : ℝ} {k : ι → ℝ}

/-- A complete Gromov–Hausdorff limit of compact spaces is compact. -/
theorem compactSpace_of_tendsto [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y]
    [CompleteSpace Y] (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) l (𝓝 0))
    (hX : ∃ᶠ i in l, CompactSpace (X i)) : CompactSpace Y := by
  refine ⟨isCompact_iff_totallyBounded_isComplete.2 ⟨totallyBounded_iff.2 fun ε hε => ?_,
    completeSpace_iff_isComplete_univ.1 inferInstance⟩⟩
  obtain ⟨i, hi, f, hf⟩ :=
    (hX.and_eventually (tendsto_correspondenceEGHDist_iff.1 h (ε / 8) (by positivity))).exists
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X i))
    (show 0 < ε / 4 by positivity)
  obtain ⟨s, -, hs⟩ := hf.exists_finset_net (N := ht.toFinset.card) (δ := ε / 4)
    ⟨ht.toFinset, le_rfl, fun x => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
      exact ⟨y, by simpa using hy, (mem_ball.1 hxy).le⟩⟩
  refine ⟨s, s.finite_toSet, fun y _ => ?_⟩
  obtain ⟨z, hz, hyz⟩ := hs y
  exact mem_iUnion₂.2 ⟨z, by simpa using hz, mem_ball.2 (by linarith)⟩

/-- A complete Gromov–Hausdorff limit of proper spaces is proper: bounded closed sets are
compact. -/
theorem properSpace_of_tendsto [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y]
    [CompleteSpace Y] (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) l (𝓝 0))
    (hX : ∃ᶠ i in l, ProperSpace (X i)) : ProperSpace Y := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨q⟩⟩
  · exact ⟨fun x => hY.elim x⟩
  refine properSpace_of_totallyBounded (q := q) (totallyBounded_closedBall_iff.2 fun r ε hε => ?_)
  obtain ⟨i, hi, hd⟩ := (hX.and_eventually (h.eventually_lt_const
    (ENNReal.ofReal_pos.2 (show 0 < ε / 32 by positivity)))).exists
  obtain ⟨p, hp⟩ := exists_isPointedApprox_of_correspondenceEGHDist_lt q hd
  obtain ⟨f, hf⟩ := hp (|r| + ε)
  obtain ⟨N, hN⟩ := totallyBounded_closedBall_iff.1
    (fun s => (isCompact_closedBall p s).totallyBounded) (|r| + ε) (ε / 4) (by positivity)
  exact ⟨N, (hf.ballHasNet (by positivity) hN).mono (by linarith [le_abs_self r]) (by linarith)
    le_rfl⟩

section Metric

variable [∀ i, MetricSpace (X i)] {Y : Type*} [MetricSpace Y] [CompleteSpace Y]

/-! ### Gromov–Hausdorff limits -/

/-- **Gromov–Hausdorff limits of Alexandrov spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Proposition 10.7.1): let `Y` be complete and locally compact, and the limit
of the spaces `X i` in the sense of Gromov and Hausdorff. If the `X i` are Alexandrov spaces of
curvature at least `k i` and `k i` converges to `κ`, then `Y` is an Alexandrov space of curvature at
least `κ`. The spaces `X i` need not be compact, and it suffices that the hypothesis on `X i` holds
for `i` in a set that meets all sets of the filter. -/
theorem isAlexandrov_of_tendsto [LocallyCompactSpace Y]
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) l (𝓝 0)) (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, IsAlexandrov (k i) (X i)) : IsAlexandrov κ Y := by
  have := isLengthSpace_of_tendsto h (hX.mono fun i H => by
    have := H.isGeodesicSpace
    infer_instance)
  have : IsGeodesicSpace Y := isGeodesicSpace_of_completeSpace
  exact (approximatesFiniteSets_of_tendsto h).isAlexandrov hk hX

/-- A complete Gromov–Hausdorff limit of compact Alexandrov spaces of curvature at least `k i`, with
`k i` converging to `κ`, is a compact Alexandrov space of curvature at least `κ`. -/
theorem compactSpace_and_isAlexandrov_of_tendsto
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) l (𝓝 0)) (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, CompactSpace (X i) ∧ IsAlexandrov (k i) (X i)) :
    CompactSpace Y ∧ IsAlexandrov κ Y := by
  have := compactSpace_of_tendsto h (hX.mono fun _ => And.left)
  exact ⟨this, isAlexandrov_of_tendsto h hk (hX.mono fun _ => And.right)⟩

/-- **Gromov–Hausdorff limits of Alexandrov spaces without local compactness**: a complete limit of
Alexandrov spaces of curvature at least `k i`, with `k i` converging to `κ`, is a length space with
the quadruple condition for `κ`, and its distances are at most `π / √κ`. -/
theorem isLengthSpace_and_quadrupleOn_of_tendsto
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) l (𝓝 0)) (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, IsAlexandrov (k i) (X i)) :
    IsLengthSpace Y ∧ QuadrupleOn κ (univ : Set Y) ∧ ∀ x y : Y, √κ * dist x y ≤ π := by
  refine ⟨isLengthSpace_of_tendsto h (hX.mono fun i H => ?_), ?_, ?_⟩
  · have := H.isGeodesicSpace
    infer_instance
  · exact (approximatesFiniteSets_of_tendsto h).quadrupleOn_univ hk
      (hX.mono fun i H p _ a _ b _ c _ _ _ _ _ _ _ => H.quadruple (k i) p a b c)
  · exact (approximatesFiniteSets_of_tendsto h).sqrt_mul_dist_le hk
      (hX.mono fun _ H => H.sqrt_mul_dist_le)

/-- **Limits and the local definition of curvature**: a complete and locally compact
Gromov–Hausdorff limit of complete length spaces of curvature at least `k i`, with `k i` converging
to `κ`, has curvature at least `κ`. Here a neighbourhood of every point satisfies the comparison,
and long segments, long circles, rays and lines are admitted for `κ > 0`. -/
theorem curvatureGE_of_tendsto [LocallyCompactSpace Y]
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) l (𝓝 0)) (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, CompleteSpace (X i) ∧ IsLengthSpace (X i) ∧ CurvatureGE (k i) (X i)) :
    CurvatureGE κ Y := by
  have := isLengthSpace_of_tendsto h (hX.mono fun i H => H.2.1)
  refine curvatureGE_iff_quadrupleOn.2 fun x => ⟨univ, univ_mem,
    (approximatesFiniteSets_of_tendsto h).quadrupleOn_univ hk (hX.mono fun i ⟨_, _, _⟩ => ?_)⟩
  exact Globalization.quadrupleOn_univ_of_forall_nhds fun x =>
    Globalization.exists_quadrupleOn_of_curvatureGE (k i) x

/-! ### Limits of pointed spaces -/

variable {p : ∀ i, X i} {q : Y}

/-- **Limits of pointed Alexandrov spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 10.7.1): if the pointed spaces `(X i, p i)` converge to the complete
pointed space `(Y, q)`, the `X i` are proper Alexandrov spaces of curvature at least `k i`, and
`k i` converges to `κ`, then `Y` is a proper Alexandrov space of curvature at least `κ`.
Finite-dimensional Alexandrov spaces are proper. -/
theorem isAlexandrov_of_tendstoPointed (h : TendstoPointed p l q) (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, ProperSpace (X i) ∧ IsAlexandrov (k i) (X i)) :
    ProperSpace Y ∧ IsAlexandrov κ Y := by
  have := h.isGeodesicSpace (hX.mono fun i ⟨h1, H⟩ => by
    have := H.isGeodesicSpace
    exact ⟨inferInstance, h1⟩)
  exact ⟨h.properSpace (hX.mono fun _ => And.left),
    (approximatesFiniteSets_of_tendstoPointed h).isAlexandrov hk (hX.mono fun _ => And.right)⟩

/-- **Limits of pointed Alexandrov spaces without local compactness**: a complete limit is a length
space with the quadruple condition, and its distances are at most `π / √κ`. -/
theorem isLengthSpace_and_quadrupleOn_of_tendstoPointed (h : TendstoPointed p l q)
    (hk : Tendsto k l (𝓝 κ)) (hX : ∃ᶠ i in l, IsAlexandrov (k i) (X i)) :
    IsLengthSpace Y ∧ QuadrupleOn κ (univ : Set Y) ∧ ∀ x y : Y, √κ * dist x y ≤ π := by
  refine ⟨h.isLengthSpace (hX.mono fun i H => ?_), ?_, ?_⟩
  · have := H.isGeodesicSpace
    infer_instance
  · exact (approximatesFiniteSets_of_tendstoPointed h).quadrupleOn_univ hk
      (hX.mono fun i H p _ a _ b _ c _ _ _ _ _ _ _ => H.quadruple (k i) p a b c)
  · exact (approximatesFiniteSets_of_tendstoPointed h).sqrt_mul_dist_le hk
      (hX.mono fun _ H => H.sqrt_mul_dist_le)

/-- **Limits of pointed spaces and the local definition of curvature**: a complete and locally
compact limit of complete pointed length spaces of curvature at least `k i`, with `k i` converging
to `κ`, has curvature at least `κ`. -/
theorem curvatureGE_of_tendstoPointed [LocallyCompactSpace Y] (h : TendstoPointed p l q)
    (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, CompleteSpace (X i) ∧ IsLengthSpace (X i) ∧ CurvatureGE (k i) (X i)) :
    CurvatureGE κ Y := by
  have := h.isLengthSpace (hX.mono fun i H => H.2.1)
  refine curvatureGE_iff_quadrupleOn.2 fun x => ⟨univ, univ_mem,
    (approximatesFiniteSets_of_tendstoPointed h).quadrupleOn_univ hk
      (hX.mono fun i ⟨_, _, _⟩ => ?_)⟩
  exact Globalization.quadrupleOn_univ_of_forall_nhds fun x =>
    Globalization.exists_quadrupleOn_of_curvatureGE (k i) x

end Metric

/-! ### The Gromov–Hausdorff space -/

/-- The space that Mathlib chooses in the isometry class of `X` is an Alexandrov space if and only
if `X` is one. -/
theorem isAlexandrov_rep_toGHSpace_iff (κ : ℝ) (X : Type u) [MetricSpace X] [CompactSpace X]
    [Nonempty X] : IsAlexandrov κ (toGHSpace X).Rep ↔ IsAlexandrov κ X := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (toGHSpace X).toGHSpace_rep
  exact isAlexandrov_congr e

/-- **The compact Alexandrov spaces of curvature at least `κ` form a closed subset of the
Gromov–Hausdorff space.** -/
theorem isClosed_setOf_isAlexandrov (κ : ℝ) : IsClosed {p : GHSpace | IsAlexandrov κ p.Rep} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  refine isAlexandrov_of_tendsto (l := atTop) (X := fun n => (q n).Rep) (k := fun _ => κ) ?_
    tendsto_const_nhds (.of_forall hq)
  rw [← tendsto_toGHSpace_iff]
  simpa only [GHSpace.toGHSpace_rep] using hlim

end TopComb.AlexandrovLimits
