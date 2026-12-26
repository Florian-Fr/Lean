module

public import TopComb.MetricConvergence.Convergence

/-!
# Convergence of finite metric spaces

This file describes the Gromov–Hausdorff convergence to a finite metric space and of finite metric
spaces with a fixed number of points.

## Main results

* `IsApproxIsometry.injective_of_forall_lt`, `IsApproxIsometry.surjective_of_forall_lt`:
  `ε`-isometries of spaces with distances larger than `ε`.
* `finite_and_card_le_of_tendsto`: a limit of spaces with at most `N` points has at most `N` points.
* `exists_subseq_tendsto_dist`: a converging sequence of spaces with `N` points has a subsequence
  whose metrics, transported to one set with `N` points, converge to a semi-metric, the pull-back of
  the metric of the limit under a surjective map from this set.
* `tendsto_iff_exists_clusters`: a sequence converges to a finite space `Y` if and only if its
  spaces split into clusters, one for each point of `Y`, whose diameters converge to zero and whose
  distances converge to the distances in `Y`.
* `tendsto_uniformEDist_iff_correspondenceEGHDist`: for spaces with as many points as the finite
  limit, Gromov–Hausdorff convergence, uniform convergence and Lipschitz convergence agree;
  `tendsto_correspondenceEGHDist_iff_exists_equiv`: they mean that the distances converge for
  suitable bijections.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

/-! ### Approximate isometries and separated points -/

section Separated

variable {X Y : Type*} {ε : ℝ} {f : X → Y}

/-- An `ε`-isometry is injective if different points of `X` have distance larger than `ε`. -/
theorem IsApproxIsometry.injective_of_forall_lt [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hf : IsApproxIsometry ε f) (h : ∀ x x' : X, x ≠ x' → ε < dist x x') :
    Function.Injective f := fun x x' hx ↦ by
  by_contra hne
  have := hf.dist_le' x x'
  rw [hx, dist_self, zero_add] at this
  exact (h x x' hne).not_ge this

/-- An `ε`-isometry is surjective if different points of `Y` have distance larger than `ε`. -/
theorem IsApproxIsometry.surjective_of_forall_lt [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hf : IsApproxIsometry ε f) (h : ∀ y y' : Y, y ≠ y' → ε < dist y y') :
    Function.Surjective f := fun y ↦ by
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  exact ⟨x, by_contra fun hne ↦ (h _ _ hne).not_ge hx⟩

end Separated

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)] {Y : Type*}
  [MetricSpace Y]

/-- If spaces converge to `Y`, then every finite subset of `Y` has eventually an injective map to
the spaces `X i` that changes distances by at most a given `ε`. -/
theorem exists_injOn_of_tendsto (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0))
    {s : Set Y} (hs : s.Finite) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∃ g : Y → X i, InjOn g s ∧
      ∀ y y', |dist (g y) (g y') - dist y y'| ≤ ε := by
  have : Finite s := hs.to_subtype
  obtain ⟨δ, hδ, hs⟩ := exists_pos_le_dist_of_finite s
  filter_upwards [tendsto_correspondenceEGHDist_iff'.1 h (min ε (δ / 2)) (by positivity)]
    with i ⟨g, hg⟩
  refine ⟨g, fun y hy y' hy' hgy ↦ ?_,
    fun y y' ↦ (hg.abs_dist_sub_le y y').trans (min_le_left _ _)⟩
  by_contra hne
  have h1 := hg.dist_le' y y'
  rw [hgy, dist_self, zero_add] at h1
  have h2 : δ ≤ dist y y' := hs ⟨y, hy⟩ ⟨y', hy'⟩ fun h ↦ hne (congrArg Subtype.val h)
  linarith [min_le_right ε (δ / 2)]

/-- **Limits of spaces with at most `N` points** have at most `N` points (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 7.4.5, second part). -/
theorem finite_and_card_le_of_tendsto {N : ℕ}
    (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0))
    (hX : ∃ᶠ i in l, Finite (X i) ∧ Nat.card (X i) ≤ N) : Finite Y ∧ Nat.card Y ≤ N := by
  have key (s : Finset Y) : s.card ≤ N := by
    obtain ⟨i, ⟨hfin, hc⟩, g, hg, -⟩ :=
      (hX.and_eventually (exists_injOn_of_tendsto h s.finite_toSet one_pos)).exists
    refine le_trans ?_ hc
    have := Nat.card_le_card_of_injective _ (injOn_iff_injective.1 hg)
    simpa using this
  have hY : Finite Y := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Y (N + 1)
    have := key s
    omega
  have := Fintype.ofFinite Y
  exact ⟨hY, by simpa [Nat.card_eq_fintype_card] using key Finset.univ⟩

/-- **Converging sequences of spaces with `N` points.** Let the spaces `X n` have `N` points and
converge to `Y`. Then there are a subsequence `X (φ n)`, bijections `e n` of `N` points with
`X (φ n)` and a surjective map `q` of the `N` points to `Y` such that the transported metrics
`d(e n i, e n j)` converge to the semi-metric `d(q i, q j)`. So `Y` is the space obtained from this
semi-metric by identifying points at distance zero (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry* (2001), Exercise 7.4.5, for a subsequence). -/
theorem exists_subseq_tendsto_dist {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {N : ℕ}
    [∀ n, Finite (X n)] (hX : ∀ n, Nat.card (X n) = N)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (e : ∀ n, Fin N ≃ X (φ n)) (q : Fin N → Y), StrictMono φ ∧
      Function.Surjective q ∧
        ∀ i j, Tendsto (fun n ↦ dist (e n i) (e n j)) atTop (𝓝 (dist (q i) (q j))) := by
  obtain ⟨hY, -⟩ := finite_and_card_le_of_tendsto (N := N) h
    (Eventually.frequently (.of_forall fun n ↦ ⟨inferInstance, (hX n).le⟩))
  let e (n : ℕ) : Fin N ≃ X n := (Finite.equivFinOfCardEq (hX n)).symm
  obtain ⟨ε, hε, hf⟩ := tendsto_correspondenceEGHDist_atTop_iff.1 h
  obtain ⟨δ, hδ, hYδ⟩ := exists_pos_le_dist_of_finite Y
  -- one of the finitely many maps from `N` points to `Y` occurs infinitely often
  obtain ⟨q, hq⟩ : ∃ q : Fin N → Y, ∃ᶠ n in atTop, Function.Surjective q ∧
      ∀ i j, |dist (q i) (q j) - dist (e n i) (e n j)| ≤ ε n := by
    by_contra! hcon
    obtain ⟨n, ⟨⟨f, hf⟩, hn⟩, hall⟩ :=
      ((hf.and (hε.eventually_lt_const hδ)).and (eventually_all.2 hcon)).exists
    obtain ⟨i, j, hij⟩ := hall (f ∘ e n) ((hf.surjective_of_forall_lt fun y y' hy ↦
      hn.trans_le (hYδ y y' hy)).comp (e n).surjective)
    exact hij.not_ge (hf.abs_dist_sub_le _ _)
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hq
  refine ⟨φ, fun n ↦ e (φ n), q, hφ, (hP 0).1, fun i j ↦ ?_⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (hε.comp hφ.tendsto_atTop))
  rw [dist_comm, Real.dist_eq]
  exact (hP n).2 i j

/-! ### Clusters -/

/-- **Convergence to a finite space.** A sequence of metric spaces `X n` converges to the finite
metric space `Y` if and only if there are sets `S n y ⊆ X n`, `y ∈ Y`, such that for all large `n`
the sets `S n y`, `y ∈ Y`, are a partition of `X n` into nonempty sets, the diameters of `S n y`
converge to zero, and the distances of the sets `S n y` and `S n y'` converge to `d(y, y')` (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 7.4.7 (2)). -/
theorem tendsto_iff_exists_clusters {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [Finite Y] :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ↔
      ∃ S : ∀ n, Y → Set (X n),
        (∀ᶠ n in atTop, (∀ y, (S n y).Nonempty) ∧ Pairwise (Function.onFun Disjoint (S n)) ∧
          ⋃ y, S n y = univ) ∧
        (∀ y, Tendsto (fun n ↦ ediam (S n y)) atTop (𝓝 0)) ∧
        ∀ y y', y ≠ y' →
          Tendsto (fun n ↦ ⨅ x ∈ S n y, infEDist x (S n y')) atTop (𝓝 (edist y y')) := by
  constructor
  · intro h
    obtain ⟨ε, hε, hf⟩ := tendsto_correspondenceEGHDist_atTop_iff.1 h
    have hf' (n : ℕ) : ∃ S : Y → Set (X n), (∃ f : X n → Y, IsApproxIsometry (ε n) f) →
        ∃ f : X n → Y, IsApproxIsometry (ε n) f ∧ ∀ y, S y = f ⁻¹' {y} := by
      by_cases hn : ∃ f : X n → Y, IsApproxIsometry (ε n) f
      · obtain ⟨f, hf⟩ := hn
        exact ⟨fun y ↦ f ⁻¹' {y}, fun _ ↦ ⟨f, hf, fun _ ↦ rfl⟩⟩
      · exact ⟨fun _ ↦ ∅, fun h ↦ absurd h hn⟩
    choose S hS using hf'
    have hS' : ∀ᶠ n in atTop, ∃ f : X n → Y, IsApproxIsometry (ε n) f ∧ ∀ y, S n y = f ⁻¹' {y} :=
      hf.mono hS
    obtain ⟨δ, hδ, hY⟩ := exists_pos_le_dist_of_finite Y
    have hsurj : ∀ᶠ n in atTop, ∃ f : X n → Y, IsApproxIsometry (ε n) f ∧
        (∀ y, S n y = f ⁻¹' {y}) ∧ Function.Surjective f := by
      filter_upwards [hS', hε.eventually_lt_const hδ] with n ⟨f, hf, hfS⟩ hn
      exact ⟨f, hf, hfS, hf.surjective_of_forall_lt fun y y' hy ↦ hn.trans_le (hY y y' hy)⟩
    have hε' : Tendsto (fun n ↦ ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hε
    refine ⟨S, ?_, fun y ↦ ?_, fun y y' hy ↦ ?_⟩
    · filter_upwards [hsurj] with n ⟨f, _, hfS, hs⟩
      refine ⟨fun y ↦ (hs y).imp fun x hx ↦ by rw [hfS]; exact hx, fun y y' hy ↦ ?_, ?_⟩
      · change Disjoint (S n y) (S n y')
        rw [hfS, hfS]
        exact Disjoint.preimage f (disjoint_singleton.2 hy)
      · simp only [hfS]
        rw [← preimage_iUnion, iUnion_singleton_eq_range]
        simp
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε'
        (.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [hS'] with n ⟨f, hf, hfS⟩
      rw [hfS]
      refine ediam_le fun x hx x' hx' ↦ ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hf.dist_le' x x'
      rwa [show f x = y from hx, show f x' = y from hx', dist_self, zero_add] at this
    · have h1 : Tendsto (fun n ↦ ENNReal.ofReal (dist y y' - ε n)) atTop (𝓝 (edist y y')) := by
        rw [edist_dist]
        simpa using ENNReal.tendsto_ofReal (hε.const_sub (dist y y'))
      have h2 : Tendsto (fun n ↦ ENNReal.ofReal (dist y y' + ε n)) atTop (𝓝 (edist y y')) := by
        rw [edist_dist]
        simpa using ENNReal.tendsto_ofReal (hε.const_add (dist y y'))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
      · filter_upwards [hS'] with n ⟨f, hf, hfS⟩
        rw [hfS, hfS]
        refine le_iInf₂ fun x hx ↦ le_infEDist.2 fun x' hx' ↦ ?_
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hf.dist_le x x'
        rw [show f x = y from hx, show f x' = y' from hx'] at this
        linarith
      · filter_upwards [hsurj] with n ⟨f, hf, hfS, hs⟩
        obtain ⟨x, hx⟩ := hs y
        obtain ⟨x', hx'⟩ := hs y'
        rw [hfS, hfS]
        refine (iInf₂_le x hx).trans
          ((infEDist_le_edist_of_mem (show x' ∈ f ⁻¹' {y'} from hx')).trans ?_)
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hf.dist_le' x x'
        rwa [hx, hx'] at this
  · rintro ⟨S, hS, hdiam, hdist⟩
    refine tendsto_correspondenceEGHDist_iff.2 fun ε hε ↦ ?_
    have h1 : ∀ᶠ n in atTop, ∀ y, ediam (S n y) ≤ ENNReal.ofReal (ε / 3) :=
      eventually_all.2 fun y ↦ (hdiam y).eventually_le_const (by positivity)
    have h2 : ∀ᶠ n in atTop, ∀ y y', y ≠ y' →
        ENNReal.ofReal (dist y y' - ε / 3) ≤ ⨅ x ∈ S n y, infEDist x (S n y') ∧
        ⨅ x ∈ S n y, infEDist x (S n y') < ENNReal.ofReal (dist y y' + ε / 3) := by
      refine eventually_all.2 fun y ↦ eventually_all.2 fun y' ↦ ?_
      by_cases hy : y = y'
      · exact .of_forall fun n h ↦ absurd hy h
      have hpos := dist_pos.2 hy
      have h3 := (hdist y y' hy).eventually_const_le (u := ENNReal.ofReal (dist y y' - ε / 3)) (by
        rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith))
      have h4 := (hdist y y' hy).eventually_lt_const (u := ENNReal.ofReal (dist y y' + ε / 3)) (by
        rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
      filter_upwards [h3, h4] with n h3 h4 _ using ⟨h3, h4⟩
    filter_upwards [hS, h1, h2] with n ⟨hne, hdisj, hun⟩ h1 h2
    have hmem (x : X n) : ∃ y, x ∈ S n y := mem_iUnion.1 (hun ▸ mem_univ x)
    choose f hf using hmem
    have hd {y : Y} {x x' : X n} (hx : x ∈ S n y) (hx' : x' ∈ S n y) : dist x x' ≤ ε / 3 := by
      have := (edist_le_ediam_of_mem hx hx').trans (h1 y)
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    have hfy {y : Y} {x : X n} (hx : x ∈ S n y) : f x = y := by
      by_contra hne'
      exact (disjoint_left.1 (hdisj hne') (hf x)) hx
    refine ⟨f, Function.Surjective.isApproxIsometry (fun y ↦ (hne y).imp fun x hx ↦ hfy hx) hε.le
      fun x x' ↦ ?_⟩
    by_cases hxx : f x = f x'
    · have h5 := hd (hf x) (hxx ▸ hf x')
      rw [hxx, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
      linarith
    · obtain ⟨h6, h7⟩ := h2 _ _ hxx
      have h8 := h6.trans ((iInf₂_le x (hf x)).trans (infEDist_le_edist_of_mem (hf x')))
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h8
      obtain ⟨z, hz⟩ := iInf_lt_iff.1 h7
      obtain ⟨hzS, hz⟩ := iInf_lt_iff.1 hz
      obtain ⟨z', hzS', hz'⟩ := infEDist_lt_iff.1 hz
      rw [edist_lt_ofReal] at hz'
      have h9 := hd (hf x) hzS
      have h10 := hd hzS' (hf x')
      exact abs_le.2 ⟨by linarith [dist_triangle4 x z z' x'], by linarith⟩

/-- A space close to a finite space `Y` has at least as many points as `Y` (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 7.4.7 (1)). -/
theorem eventually_exists_injective [Finite Y]
    (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0)) :
    ∀ᶠ i in l, ∃ g : Y → X i, Function.Injective g :=
  (exists_injOn_of_tendsto h finite_univ one_pos).mono fun _ ⟨g, hg, _⟩ ↦
    ⟨g, injOn_univ.1 hg⟩

/-! ### Spaces with a fixed number of points -/

section Card

variable [∀ i, Finite (X i)] [Finite Y]

/-- **Spaces with as many points as the finite limit.** Then Gromov–Hausdorff convergence means that
the distances converge for suitable bijections: for every `ε > 0` there are eventually bijections
`X i → Y` that change distances by at most `ε` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), Exercise 7.4.8). -/
theorem tendsto_correspondenceEGHDist_iff_exists_equiv (hX : ∀ i, Nat.card (X i) = Nat.card Y) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ i in l, ∃ e : X i ≃ Y, ∀ x x', |dist (e x) (e x') - dist x x'| ≤ ε := by
  rw [tendsto_correspondenceEGHDist_iff]
  obtain ⟨δ, hδ, hY⟩ := exists_pos_le_dist_of_finite Y
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ (h ε hε).mono fun i ⟨e, he⟩ ↦
    ⟨e, e.surjective.isApproxIsometry hε.le he⟩⟩
  filter_upwards [h (min ε (δ / 2)) (by positivity)] with i ⟨f, hf⟩
  have hs : Function.Surjective f := hf.surjective_of_forall_lt fun y y' hy ↦ by
    linarith [hY y y' hy, min_le_right ε (δ / 2)]
  have hb : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).2 ⟨hs, hX i⟩
  exact ⟨Equiv.ofBijective f hb, fun x x' ↦ (hf.abs_dist_sub_le x x').trans (min_le_left _ _)⟩

/-- For spaces with as many points as the finite limit, Gromov–Hausdorff convergence and uniform
convergence agree (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 7.4.8). -/
theorem tendsto_uniformEDist_iff_correspondenceEGHDist (hX : ∀ i, Nat.card (X i) = Nat.card Y) :
    Tendsto (fun i ↦ uniformEDist (X i) Y) l (𝓝 0) ↔
      Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) := by
  refine ⟨tendsto_correspondenceEGHDist_of_uniformEDist, fun h ↦ tendsto_uniformEDist_iff.2 ?_⟩
  intro ε hε
  filter_upwards [(tendsto_correspondenceEGHDist_iff_exists_equiv hX).1 h ε hε] with i ⟨e, he⟩
  exact ⟨⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩, he⟩

/-- For spaces with as many points as the finite limit, Gromov–Hausdorff convergence and Lipschitz
convergence agree (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 7.4.8). -/
theorem tendsto_lipschitzEDist_iff_correspondenceEGHDist (hX : ∀ i, Nat.card (X i) = Nat.card Y) :
    Tendsto (fun i ↦ lipschitzEDist (X i) Y) l (𝓝 0) ↔
      Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) :=
  tendsto_lipschitzEDist_iff_uniformEDist.trans
    (tendsto_uniformEDist_iff_correspondenceEGHDist hX)

end Card

end TopComb.MetricConvergence
