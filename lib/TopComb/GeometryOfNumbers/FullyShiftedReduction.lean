module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TopComb.GeometryOfNumbers.FullyShiftedBodies
public import TopComb.MetricConvergence.HausdorffLimits
public import TopComb.PowerDiagrams.ConvexConvergence

/-!
# Reduction to fully shifted bodies

For every anti-blocking body `B` in `ℝ^n` there is a fully shifted body with the same volume, at
least as many integer points, at most as many integer points in the interior, and, up to a
permutation, larger intercepts.

* `CompressionClass B`: the anti-blocking bodies that are compared with `B` in this way;
* `isCompact_compressionClass`: this class is compact for the Hausdorff distance, as a set of convex
  bodies in Euclidean space;
* `exists_isFullyShifted`: **the reduction theorem**.

The class is preserved by all compressions `compress i j`, `i < j`, and a body of the class with the
smallest integral of `exp (∑ k * x k)` is equal to all its compressions.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Proposition 3.3.
-/

@[expose] public section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace TopComb.GeometryOfNumbers

variable {n : ℕ} {B : Set (Fin n → ℝ)}

/-- **The class of the bodies compared with `B`**: anti-blocking bodies with the volume of `B`, with
at least as many integer points, at most as many integer points in the interior, and intercepts that
are at least the intercepts of `B` after a permutation of the coordinates. -/
structure CompressionClass (B L : Set (Fin n → ℝ)) : Prop where
  isAntiBlocking : IsAntiBlocking L
  volume_eq : volume L = volume B
  ncard_le : (integerPoints B).ncard ≤ (integerPoints L).ncard
  ncard_interior_le : (integerPoints (interior L)).ncard ≤ (integerPoints (interior B)).ncard
  exists_perm : ∃ τ : Equiv.Perm (Fin n), ∀ k, intercept B k ≤ intercept L (τ k)

theorem CompressionClass.refl (hB : IsAntiBlocking B) : CompressionClass B B :=
  ⟨hB, rfl, le_rfl, le_rfl, 1, fun _ => le_rfl⟩

theorem CompressionClass.compress {L : Set (Fin n → ℝ)} (hL : CompressionClass B L) {i j : Fin n}
    (h : i ≠ j) : CompressionClass B (compress h L) := by
  have h1 := hL.isAntiBlocking
  obtain ⟨τ, hτ⟩ := hL.exists_perm
  obtain ⟨σ, hσ⟩ := exists_perm_intercept_compress h1 h
  exact ⟨h1.compress h, (volume_compress h h1.isCompact h1.convex).trans hL.volume_eq,
    hL.ncard_le.trans (ncard_integerPoints_le_compress h h1.isCompact h1.convex),
    (ncard_integerPoints_interior_compress_le h h1.isCompact h1.convex h1.interior_nonempty).trans
      hL.ncard_interior_le, σ * τ, fun k => (hτ k).trans (hσ _)⟩

/-- An anti-blocking body with intercepts `b_i` contains the box with the sides `b_i / n`. -/
theorem IsAntiBlocking.prod_div_le_volume {L : Set (Fin n → ℝ)} (hL : IsAntiBlocking L) :
    ENNReal.ofReal (∏ i, intercept L i / n) ≤ volume L := by
  have h1 : Set.pi univ (fun i => Icc 0 (intercept L i / n)) ⊆ L := fun x hx => by
    refine hL.mem_of_sum_div_le_one (fun i => (hx i trivial).1) ?_
    calc ∑ i, x i / intercept L i ≤ ∑ _i : Fin n, (1 : ℝ) / n := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h2 := (hx i trivial).2
          have h3 := hL.intercept_pos i
          rw [div_le_iff₀ h3]
          calc x i ≤ intercept L i / n := h2
            _ = _ := by ring
      _ ≤ 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
          exact mul_inv_le_one
  refine le_trans (le_of_eq ?_) (measure_mono h1)
  rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ =>
    div_nonneg (hL.intercept_nonneg i) (Nat.cast_nonneg n)]
  simp

/-- The bodies of the class lie in a common box. -/
theorem CompressionClass.exists_bound (hB : IsAntiBlocking B) :
    ∃ J : ℝ, ∀ L, CompressionClass B L → ∀ x ∈ L, ∀ i, x i ∈ Icc 0 J := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, fun _ _ _ _ i => hn.elim i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min (intercept B)
  set η := intercept B i₀
  have hη : 0 < η := hB.intercept_pos i₀
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos i₀
    exact_mod_cast this
  refine ⟨volume.real B * n / (η / n) ^ (n - 1), fun L hL x hx i =>
    ⟨hL.isAntiBlocking.nonneg x hx i, (hL.isAntiBlocking.le_intercept hx i).trans ?_⟩⟩
  have h1 := hL.isAntiBlocking.prod_div_le_volume
  rw [hL.volume_eq] at h1
  have hp : 0 ≤ ∏ k, intercept L k / n := Finset.prod_nonneg fun k _ =>
    div_nonneg (hL.isAntiBlocking.intercept_nonneg k) hn0.le
  have h2 : ∏ k, intercept L k / n ≤ volume.real B :=
    (ENNReal.ofReal_le_iff_le_toReal hB.isCompact.measure_lt_top.ne).1 h1
  obtain ⟨τ, hτ⟩ := hL.exists_perm
  have h3 (k : Fin n) : η ≤ intercept L k := by
    have := (hi₀ (τ.symm k)).trans (hτ (τ.symm k))
    simpa using this
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h2
  have h4 : (η / n) ^ (n - 1) ≤ ∏ k ∈ Finset.univ.erase i, intercept L k / n := by
    have h5 : (Finset.univ.erase i).card = n - 1 := by simp
    rw [← h5]
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by gcongr; exact h3 k
  have h5 : intercept L i / n * (η / n) ^ (n - 1) ≤ volume.real B :=
    (mul_le_mul_of_nonneg_left h4
      (div_nonneg (hL.isAntiBlocking.intercept_nonneg i) hn0.le)).trans h2
  rw [le_div_iff₀ (by positivity)]
  calc intercept L i * (η / n) ^ (n - 1) = intercept L i / n * (η / n) ^ (n - 1) * n := by
        field_simp
    _ ≤ _ := by gcongr

/-! ### Limits -/

/-- The set of the coordinate vectors of the points of a convex body in Euclidean space. -/
def coords (C : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (Fin n → ℝ) :=
  {x | WithLp.toLp 2 x ∈ C}

theorem coords_eq_image (C : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    coords C = EuclideanSpace.equiv (Fin n) ℝ '' (C : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  exact ⟨fun hx => ⟨_, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

theorem convex_coords (C : ConvexBody (EuclideanSpace ℝ (Fin n))) : Convex ℝ (coords C) := by
  rw [coords_eq_image]
  exact C.convex.linear_image (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap

theorem isCompact_coords (C : ConvexBody (EuclideanSpace ℝ (Fin n))) : IsCompact (coords C) := by
  rw [coords_eq_image]
  exact C.isCompact.image (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- Every compact convex nonempty set of coordinate vectors comes from a convex body. -/
theorem exists_coords_eq {L : Set (Fin n → ℝ)} (hc : IsCompact L) (hL : Convex ℝ L)
    (hne : L.Nonempty) : ∃ C, coords C = L := by
  refine ⟨⟨(EuclideanSpace.equiv (Fin n) ℝ).symm '' L,
    hL.linear_image (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv.toLinearMap,
    hc.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous, hne.image _⟩, ?_⟩
  rw [coords_eq_image]
  change _ '' (_ '' L) = L
  rw [image_image]
  exact image_id L

/-- Integrals over the coordinate vectors. -/
theorem lintegral_coords (C : ConvexBody (EuclideanSpace ℝ (Fin n))) {F : (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ x in coords C, F x =
      (volume.withDensity fun y : EuclideanSpace ℝ (Fin n) => F (WithLp.ofLp y)) C := by
  rw [withDensity_apply _ C.isCompact.measurableSet]
  have h := (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage
    (isCompact_coords C).measurableSet hF
  rw [← h]
  rfl

section Limits

variable {u : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n))} {C : ConvexBody (EuclideanSpace ℝ (Fin n))}

theorem eventually_exists_coords_near (h : Tendsto u atTop (𝓝 C)) {x : Fin n → ℝ}
    (hx : x ∈ coords C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∃ y ∈ coords (u m), ∀ i, |x i - y i| < ε := by
  filter_upwards [h (Metric.ball_mem_nhds C hε)] with m hm
  obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (r := ε)
    (show WithLp.toLp 2 x ∈ (C : Set _) from hx)
    (by rw [ConvexBody.hausdorffDist_coe, dist_comm]; exact hm) ConvexBody.hausdorffEDist_ne_top
  refine ⟨WithLp.ofLp y, hy, fun i => ?_⟩
  exact (by simpa [Real.dist_eq] using PiLp.dist_apply_le (p := 2) (WithLp.toLp 2 x) y i :
    |x i - y i| ≤ _).trans_lt hxy

theorem mem_coords_of_frequently (h : Tendsto u atTop (𝓝 C)) {x : Fin n → ℝ}
    (hx : ∀ ε > 0, ∃ᶠ m in atTop, ∃ y ∈ coords (u m), ∀ i, |x i - y i| < ε) : x ∈ coords C := by
  have h1 : IsClosed (coords C) := (isCompact_coords C).isClosed
  rw [← h1.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, ⟨y, hy, hxy⟩, hm⟩ :=
    ((hx (ε / 2) (half_pos hε)).and_eventually (h (Metric.ball_mem_nhds C (half_pos hε)))).exists
  obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (r := ε / 2)
    (show WithLp.toLp 2 y ∈ (u m : Set _) from hy)
    (by rw [ConvexBody.hausdorffDist_coe]; exact hm) ConvexBody.hausdorffEDist_ne_top
  refine ⟨WithLp.ofLp z, hz, (dist_pi_lt_iff hε).2 fun i => ?_⟩
  have h2 : |y i - z i| < ε / 2 :=
    (by simpa [Real.dist_eq] using PiLp.dist_apply_le (p := 2) (WithLp.toLp 2 y) z i :
      |y i - z i| ≤ _).trans_lt hyz
  calc dist (x i) (z i) ≤ |x i - y i| + |y i - z i| := abs_sub_le _ _ _
    _ < ε := by linarith [hxy i]

/-- The class is closed under limits. -/
theorem compressionClass_of_tendsto (hB : IsAntiBlocking B) (h : Tendsto u atTop (𝓝 C))
    (hu : ∀ m, CompressionClass B (coords (u m))) : CompressionClass B (coords C) := by
  have hmem {x : Fin n → ℝ} (hx : ∃ᶠ m in atTop, x ∈ coords (u m)) : x ∈ coords C :=
    mem_coords_of_frequently h fun ε hε => hx.mono fun m hm => ⟨x, hm, fun i => by simpa using hε⟩
  -- the volume
  have hvol (D : ConvexBody (EuclideanSpace ℝ (Fin n))) : volume (coords D) =
      volume (D : Set (EuclideanSpace ℝ (Fin n))) := by
    have := lintegral_coords D (F := 1) measurable_one
    simpa using this
  have h1 : volume (coords C) = volume B := by
    have h2 := (ConvexConvergence.tendsto_measure_convexBody
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        Measure.AbsolutelyContinuous.rfl C).comp h
    rw [hvol]
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun m => ?_)
    rw [comp_apply, ← hvol, (hu m).volume_eq]
  -- the order property
  have hnonneg : ∀ x ∈ coords C, 0 ≤ x := fun x hx i => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, y, hy, hxy⟩ := (eventually_exists_coords_near h hx hε).exists
    have h3 : 0 ≤ y i := (hu m).isAntiBlocking.nonneg y hy i
    have := (abs_lt.1 (hxy i)).1
    simp only [Pi.zero_apply]
    linarith
  have hC : IsAntiBlocking (coords C) := by
    refine ⟨convex_coords C, isCompact_coords C, interior_nonempty_of_volume_ne_zero
      (convex_coords C)
        (by rw [h1]; exact volume_ne_zero_of_interior_nonempty hB.interior_nonempty),
      hnonneg, fun x hx y hy hyx => ?_⟩
    refine mem_coords_of_frequently h fun ε hε => Eventually.frequently ?_
    filter_upwards [eventually_exists_coords_near h hx hε] with m ⟨z, hz, hxz⟩
    refine ⟨y ⊓ z, (hu m).isAntiBlocking.mem_of_le z hz _
      (le_inf hy ((hu m).isAntiBlocking.nonneg z hz)) inf_le_right, fun i => ?_⟩
    have h3 := abs_lt.1 (hxz i)
    have h4 : y i ≤ x i := hyx i
    simp only [Pi.inf_apply]
    rcases min_cases (y i) (z i) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5, abs_lt] <;>
      constructor <;> linarith
  refine ⟨hC, h1, ?_, ?_, ?_⟩
  · -- integer points
    obtain ⟨J, hJ⟩ := CompressionClass.exists_bound hB
    have hfin : (integerPoints (Set.pi univ fun _ : Fin n => Icc (0 : ℝ) J)).Finite :=
      finite_integerPoints (isCompact_univ_pi fun _ => isCompact_Icc).isBounded
    have h3 : ∀ᶠ m in atTop, ∀ z ∈ integerPoints (Set.pi univ fun _ : Fin n => Icc (0 : ℝ) J),
        z ∈ integerPoints (coords (u m)) → z ∈ integerPoints (coords C) := by
      refine (eventually_all_finite hfin).2 fun z _ => ?_
      by_cases hz : z ∈ integerPoints (coords C)
      · exact .of_forall fun _ _ => hz
      · have h4 : ∀ᶠ m in atTop, ¬ z ∈ integerPoints (coords (u m)) :=
          not_frequently.1 fun h5 => hz (hmem h5)
        exact h4.mono fun m hm h => absurd h hm
    obtain ⟨m, hm⟩ := h3.exists
    refine (hu m).ncard_le.trans (ncard_le_ncard (fun z hz => hm z (fun i _ => ?_) hz)
      (finite_integerPoints (isCompact_coords C).isBounded))
    exact hJ _ (hu m) _ hz i
  · -- integer points in the interior
    have hfin : (integerPoints (interior (coords C))).Finite :=
      finite_integerPoints ((isCompact_coords C).isBounded.subset interior_subset)
    have h3 : ∀ᶠ m in atTop, ∀ z ∈ integerPoints (interior (coords C)),
        z ∈ integerPoints (interior (coords (u m))) := by
      refine (eventually_all_finite hfin).2 fun z hz => ?_
      obtain ⟨h4, ε, hε, h5⟩ := hC.mem_interior_iff.1 hz
      filter_upwards [eventually_exists_coords_near h h5 (half_pos hε)] with m ⟨y, hy, hxy⟩
      refine (hu m).isAntiBlocking.mem_interior_iff.2 ⟨h4, ε / 2, half_pos hε,
        (hu m).isAntiBlocking.mem_of_le y hy _ (fun i => ?_) fun i => ?_⟩
      · have := h4 i
        simp only [Pi.zero_apply]
        positivity
      · have := (abs_lt.1 (hxy i)).2
        simp only
        linarith
    obtain ⟨m, hm⟩ := h3.exists
    exact (ncard_le_ncard hm (finite_integerPoints
      ((isCompact_coords (u m)).isBounded.subset interior_subset))).trans (hu m).ncard_interior_le
  · -- intercepts
    choose τ hτ using fun m => (hu m).exists_perm
    obtain ⟨σ, hσ⟩ : ∃ σ, ∃ᶠ m in atTop, τ m = σ := by
      by_contra hne
      push Not at hne
      have h3 : ∀ᶠ m in atTop, ∀ σ, τ m ≠ σ :=
        eventually_all.2 fun σ => not_frequently.1 (by simpa using hne σ)
      obtain ⟨m, hm⟩ := h3.exists
      exact hm _ rfl
    refine ⟨σ, fun k => (hC.single_mem_iff (hB.intercept_nonneg k)).1
        (hmem (hσ.mono fun m hm => ?_))⟩
    have := hτ m k
    rw [hm] at this
    exact ((hu m).isAntiBlocking.single_mem_iff (hB.intercept_nonneg k)).2 this

end Limits

private theorem isCompact_setOf_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsCompact K) :
    IsCompact {C : ConvexBody E | (C : Set E) ⊆ K} := by
  let F : ConvexBody E → TopologicalSpace.NonemptyCompacts E :=
    fun C => ⟨⟨C, C.isCompact⟩, C.nonempty⟩
  have hF : Isometry F := Isometry.of_dist_eq fun A B => TopologicalSpace.NonemptyCompacts.dist_eq
  rw [hF.isEmbedding.isCompact_iff]
  convert MetricConvergence.isCompact_setOf_convex_subset_nonemptyCompacts hK using 1
  ext A
  exact ⟨by rintro ⟨C, hC, rfl⟩; exact ⟨C.convex, hC⟩,
    fun h => ⟨⟨A, h.1, A.isCompact, A.nonempty⟩, h.2, rfl⟩⟩

/-- **The class of the bodies compared with `B` is compact** for the Hausdorff distance. -/
theorem isCompact_compressionClass (hB : IsAntiBlocking B) :
    IsCompact {C : ConvexBody (EuclideanSpace ℝ (Fin n)) | CompressionClass B (coords C)} := by
  obtain ⟨J, hJ⟩ := CompressionClass.exists_bound hB
  have hbox : IsCompact ((EuclideanSpace.equiv (Fin n) ℝ).symm ''
      Set.pi univ fun _ : Fin n => Icc (0 : ℝ) J) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
        (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  refine (isCompact_setOf_subset hbox).of_isClosed_subset ?_ ?_
  · refine isClosed_of_closure_subset fun C hC => ?_
    obtain ⟨u, hu, h⟩ := mem_closure_iff_seq_limit.1 hC
    exact compressionClass_of_tendsto hB h hu
  · intro C hC y hy
    exact ⟨WithLp.ofLp y, fun i _ => hJ _ hC _ hy i, rfl⟩

/-- **Reduction to a fully shifted body.** For every anti-blocking body `B` there is a fully shifted
body with the same volume, at least as many integer points, at most as many integer points in the
interior, and intercepts that are at least the intercepts of `B` after a permutation of the
coordinates. -/
theorem exists_isFullyShifted (hB : IsAntiBlocking B) :
    ∃ A, IsFullyShifted A ∧ CompressionClass B A := by
  let c : Fin n → ℝ := fun k => (k : ℕ)
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      Real.exp (∑ k, c k * WithLp.ofLp y k) := by fun_prop
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.withDensity fun y => expWeight c (WithLp.ofLp y)
  have : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hcont
  have hμ : Continuous fun C : ConvexBody (EuclideanSpace ℝ (Fin n)) => μ C :=
    continuous_iff_continuousAt.2 fun C =>
      ConvexConvergence.tendsto_measure_convexBody (withDensity_absolutelyContinuous _ _) C
  obtain ⟨C₀, hC₀⟩ := exists_coords_eq hB.isCompact hB.convex ⟨0, hB.zero_mem⟩
  obtain ⟨C, hC, hmin⟩ := (isCompact_compressionClass hB).exists_isMinOn
    ⟨C₀, by rw [Set.mem_ofPred_eq, hC₀]; exact .refl hB⟩ hμ.continuousOn
  have hC' : CompressionClass B (coords C) := hC
  refine ⟨coords C, (isFullyShifted_iff_compress hC'.isAntiBlocking).2 fun i j h => ?_, hC'⟩
  refine compress_eq_self_of_lintegral_le hC'.isAntiBlocking h.ne (c := c)
    (by simpa [c] using h) ?_
  have h1 := hC'.compress h.ne
  obtain ⟨D, hD⟩ := exists_coords_eq h1.isAntiBlocking.isCompact h1.isAntiBlocking.convex
    ⟨0, h1.isAntiBlocking.zero_mem⟩
  rw [← hD] at h1 ⊢
  rw [lintegral_coords C (measurable_expWeight c), lintegral_coords D (measurable_expWeight c)]
  exact hmin h1

/-- The intercepts of the fully shifted body bound a nonincreasing sequence: if `r` is nonincreasing
and `r k ≤ a (τ k)` for a permutation `τ` and a nonincreasing sequence `a`, then `r ≤ a`. -/
theorem le_of_antitone_of_perm {r a : Fin n → ℝ} (hr : Antitone r) (ha : Antitone a)
    (τ : Equiv.Perm (Fin n)) (h : ∀ k, r k ≤ a (τ k)) (k : Fin n) : r k ≤ a k := by
  obtain ⟨l, hl, hkl⟩ : ∃ l ≤ k, k ≤ τ l := by
    by_contra hne
    push Not at hne
    have h1 : (Finset.Iic k).image τ ⊆ Finset.Iio k := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Iio.2 (hne l (Finset.mem_Iic.1 hl))
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ τ.injective, Fin.card_Iic, Fin.card_Iio] at h2
    omega
  exact (hr hl).trans ((h l).trans (ha hkl))

end TopComb.GeometryOfNumbers
