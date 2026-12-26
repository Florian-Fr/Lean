module

public import TopComb.PeriodicMetrics.Orbits

/-!
# Periodic metrics on a vector space

Let `L` be a lattice in a finite-dimensional real vector space `V`, for example `ℤⁿ` in `ℝⁿ`. A
`PeriodicMetric L` is a metric on `V` that induces the topology of `V` and is invariant under the
translations by the elements of `L`; it is the same as a metric on the torus `V / L`, if both are
length metrics. The function is `d.dist : V → V → ℝ`, and `d.Space` is the space `V` with the metric
`d`. A periodic length metric is a periodic metric `d` with `[IsLengthSpace d.Space]`.

The orbits of `L` in `d.Space` define the **stable norm** `d.stableNorm` of `d`, a seminorm on `V`.

* `tendsto_dist_nsmul_div`: `d (x, x + n • v) / n` tends to the stable norm of `v ∈ L`.
* `exists_abs_dist_sub_stableNorm_le_add`: `d (x, y)` and the stable norm of `x - y` differ by at
  most `ε * ‖x - y‖ + C`.
* For a length metric the stable norm is a norm (`exists_mul_norm_le_stableNorm`), and `d (x, y)`
  and the stable norm of `x - y` differ by a bounded function (`exists_abs_dist_sub_stableNorm_le`,
  theorem of D. Burago), in every dimension.

The number `d.translationLength v` is the infimum of the distances `d (x, x + v)`. For a length
metric and `v ∈ L` it is the length of a shortest loop in the torus with the rotation vector `v`.

* `exists_translationLength_eq`: the infimum is attained.
* `translationLength_nsmul_le`, `tendsto_translationLength_nsmul_div`

## References

* D. Burago, *Periodic metrics*, 1992
* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.5
-/

@[expose] public section

open Filter Module Set Topology Metric TauCeti TopComb.QuasiIsometries

namespace TopComb.PeriodicMetrics

variable {V : Type*} [NormedAddCommGroup V]

/-- A **periodic metric** for a lattice `L` in `V`: a metric on `V` that induces the topology of `V`
and is invariant under the translations by the elements of `L`. -/
structure PeriodicMetric (L : Submodule ℤ V) where
  /-- The metric. -/
  toMetricSpace : MetricSpace V
  /-- The metric induces the topology of `V`. -/
  topology_eq : toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace V)
  /-- The metric is invariant under the lattice. -/
  dist_add_right' : ∀ g ∈ L, ∀ x y : V, toMetricSpace.dist (x + g) (y + g) = toMetricSpace.dist x y

namespace PeriodicMetric

variable {L : Submodule ℤ V}

/-- The distance function of a periodic metric. -/
def dist (d : PeriodicMetric L) (x y : V) : ℝ := d.toMetricSpace.dist x y

/-- The space `V` with a periodic metric. -/
@[nolint unusedArguments]
def Space (_d : PeriodicMetric L) : Type _ := V

variable (d : PeriodicMetric L)

noncomputable instance : MetricSpace d.Space := d.toMetricSpace

instance : AddAction L d.Space := inferInstanceAs (AddAction L V)

/-- The identity map from `V` to `V` with a periodic metric. -/
def toSpace : V ≃ₜ d.Space where
  toEquiv := Equiv.refl V
  continuous_toFun := continuous_id_iff_le.2 d.topology_eq.ge
  continuous_invFun := continuous_id_iff_le.2 d.topology_eq.le

theorem dist_toSpace (x y : V) : Dist.dist (d.toSpace x) (d.toSpace y) = d.dist x y := rfl

theorem toSpace_vadd (g : L) (x : V) : g +ᵥ d.toSpace x = d.toSpace (g + x) := rfl

theorem dist_self (x : V) : d.dist x x = 0 := _root_.dist_self (d.toSpace x)

theorem dist_comm (x y : V) : d.dist x y = d.dist y x :=
  _root_.dist_comm (d.toSpace x) (d.toSpace y)

theorem dist_nonneg (x y : V) : 0 ≤ d.dist x y := _root_.dist_nonneg (x := d.toSpace x)

theorem dist_triangle (x y z : V) : d.dist x z ≤ d.dist x y + d.dist y z :=
  _root_.dist_triangle (d.toSpace x) (d.toSpace y) (d.toSpace z)

theorem dist_eq_zero {x y : V} : d.dist x y = 0 ↔ x = y :=
  (_root_.dist_eq_zero (x := d.toSpace x) (y := d.toSpace y)).trans d.toSpace.injective.eq_iff

theorem dist_add_right {g : V} (hg : g ∈ L) (x y : V) : d.dist (x + g) (y + g) = d.dist x y :=
  d.dist_add_right' g hg x y

theorem dist_add_left {g : V} (hg : g ∈ L) (x y : V) : d.dist (g + x) (g + y) = d.dist x y := by
  rw [add_comm g, add_comm g, d.dist_add_right hg]

instance : IsIsometricVAdd L d.Space :=
  ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ d.dist_add_left g.2 (d.toSpace.symm x) (d.toSpace.symm y)⟩

theorem continuous_dist : Continuous fun q : V × V ↦ d.dist q.1 q.2 :=
  (d.toSpace.continuous.comp continuous_fst).dist (d.toSpace.continuous.comp continuous_snd)

/-- A metric space `X` with a homeomorphism to `V` such that the translations by the elements of `L`
are isometries of `X` defines a periodic metric. -/
def ofHomeomorph {X : Type*} [MetricSpace X] (h : X ≃ₜ V)
    (hh : ∀ g ∈ L, ∀ x y : V, Dist.dist (h.symm (x + g)) (h.symm (y + g)) =
      Dist.dist (h.symm x) (h.symm y)) : PeriodicMetric L where
  toMetricSpace := .induced h.symm h.symm.injective inferInstance
  topology_eq := h.symm.isInducing.eq_induced.symm
  dist_add_right' := hh

theorem ofHomeomorph_dist {X : Type*} [MetricSpace X] (h : X ≃ₜ V)
    (hh : ∀ g ∈ L, ∀ x y : V, Dist.dist (h.symm (x + g)) (h.symm (y + g)) =
      Dist.dist (h.symm x) (h.symm y)) (x y : V) :
    (ofHomeomorph h hh).dist x y = Dist.dist (h.symm x) (h.symm y) := rfl

/-- The space of `ofHomeomorph h` is isometric to the given metric space. -/
def ofHomeomorphIsometryEquiv {X : Type*} [MetricSpace X] (h : X ≃ₜ V)
    (hh : ∀ g ∈ L, ∀ x y : V, Dist.dist (h.symm (x + g)) (h.symm (y + g)) =
      Dist.dist (h.symm x) (h.symm y)) : (ofHomeomorph h hh).Space ≃ᵢ X where
  toEquiv := h.symm.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The metric of a norm is periodic for every lattice. -/
def ofNorm (L : Submodule ℤ V) : PeriodicMetric L where
  toMetricSpace := inferInstance
  topology_eq := rfl
  dist_add_right' _ _ _ _ := _root_.dist_add_right _ _ _

@[simp]
theorem ofNorm_dist (x y : V) : (ofNorm L).dist x y = ‖x - y‖ := dist_eq_norm x y

/-! ### Distances and translations -/

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- Every point has bounded distance from the orbit of `x`. -/
theorem exists_forall_exists_dist_le (x : V) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : V, ∃ g : L, d.dist (x + g) y ≤ D := by
  obtain ⟨r, E, -, hE, -⟩ := exists_rounding L
  obtain ⟨D, hD⟩ := ((isCompact_closedBall x E).image
    (d.continuous_dist.comp (Continuous.prodMk_right x))).bddAbove
  refine ⟨max D 0, le_max_right _ _, fun y ↦ ⟨r (y - x), ?_⟩⟩
  have h1 : y - r (y - x) ∈ closedBall x E := by
    rw [mem_closedBall, dist_eq_norm, ← norm_neg]
    convert hE (y - x) using 2
    abel
  have h2 := d.dist_add_right (r (y - x)).2 x (y - r (y - x))
  rw [sub_add_cancel] at h2
  rw [h2]
  exact (hD ⟨_, h1, rfl⟩).trans (le_max_left _ _)

instance : CompactSpace (AddAction.orbitRel.Quotient L d.Space) := by
  obtain ⟨r, E, -, hE, -⟩ := exists_rounding L
  have h : range (Quotient.mk'' ∘ d.toSpace ∘ ((↑) : closedBall (0 : V) E → V) :
      closedBall (0 : V) E → AddAction.orbitRel.Quotient L d.Space) = univ := by
    refine range_eq_univ.2 fun q ↦ ?_
    induction q using Quotient.inductionOn' with | h y => ?_
    refine ⟨⟨d.toSpace.symm y - r (d.toSpace.symm y), ?_⟩, Quotient.sound' ?_⟩
    · rw [mem_closedBall_zero_iff, norm_sub_rev]
      exact hE _
    · refine ⟨-r (d.toSpace.symm y), ?_⟩
      change ((-r (d.toSpace.symm y) : L) : V) + d.toSpace.symm y = _
      push_cast
      rw [neg_add_eq_sub]
      rfl
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : V) E)
  refine ⟨h ▸ isCompact_range (Continuous.comp continuous_quotient_mk'
    (d.toSpace.continuous.comp continuous_subtype_val))⟩

omit [IsZLattice ℝ L] in
theorem properlyDiscontinuousVAdd : ProperlyDiscontinuousVAdd L d.Space where
  finite_disjoint_inter_image {K M} hK hM := by
    have hK' := hK.image d.toSpace.symm.continuous
    have hM' := hM.image d.toSpace.symm.continuous
    obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
    obtain ⟨R', hR'⟩ := hM'.isBounded.exists_norm_le
    refine (finite_norm_le (L := L) (R + R')).subset ?_
    rintro g ⟨_, ⟨y, hy, rfl⟩, hz⟩
    have h1 := hR _ ⟨y, hy, rfl⟩
    have h2 := hR' _ ⟨_, hz, rfl⟩
    have h3 : (g : V) = d.toSpace.symm (g +ᵥ y) - d.toSpace.symm y :=
      (add_sub_cancel_right (g : V) (d.toSpace.symm y)).symm
    change ‖(g : V)‖ ≤ R + R'
    rw [h3]
    linarith [norm_sub_le (d.toSpace.symm (g +ᵥ y)) (d.toSpace.symm y)]

instance : ProperlyDiscontinuousVAdd L d.Space := d.properlyDiscontinuousVAdd

/-! ### The stable norm -/

/-- The **stable norm** of a periodic metric. -/
noncomputable def stableNorm : Seminorm ℝ V :=
  PeriodicMetrics.stableNorm (orbitSeminorm L (d.toSpace 0))

theorem stableNorm_eq (x : V) :
    d.stableNorm = PeriodicMetrics.stableNorm (orbitSeminorm L (d.toSpace x)) :=
  stableNorm_orbitSeminorm_eq L _ _

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem orbitSeminorm_toSpace (x : V) (g : L) : orbitSeminorm L (d.toSpace x) g =
    d.dist x (x + g) := by
  rw [orbitSeminorm_apply, toSpace_vadd, dist_toSpace, add_comm]

/-- `d (x, x + n • v) / n` tends to the stable norm of `v`, for every `v ∈ L`. -/
theorem tendsto_dist_nsmul_div (x : V) {v : V} (hv : v ∈ L) :
    Tendsto (fun n : ℕ ↦ d.dist x (x + n • v) / n) atTop (𝓝 (d.stableNorm v)) := by
  have h := tendsto_stableNorm (orbitSeminorm L (d.toSpace x)) ⟨v, hv⟩
  rw [← d.stableNorm_eq x] at h
  exact h.congr fun n ↦ by rw [orbitSeminorm_toSpace]; rfl

theorem stableNorm_le_dist (x : V) {v : V} (hv : v ∈ L) : d.stableNorm v ≤ d.dist x (x + v) := by
  rw [d.stableNorm_eq x, ← d.orbitSeminorm_toSpace x ⟨v, hv⟩]
  exact stableNorm_le _ ⟨v, hv⟩

/-- An upper bound for the differences `d (0, g) - N g` at the points of the lattice, where `N` is
the stable norm, gives a bound for `d (x, y) - N (x - y)` at all points. -/
private theorem exists_abs_sub_le_aux {ε C : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g : L, orbitSeminorm L (d.toSpace 0) g ≤ d.stableNorm g + ε * ‖g‖ + C) :
    ∃ C' : ℝ, ∀ x y : V, |d.dist x y - d.stableNorm (x - y)| ≤ ε * ‖x - y‖ + C' := by
  obtain ⟨D, hD0, hD⟩ := d.exists_forall_exists_dist_le 0
  obtain ⟨K, hK, hKN⟩ := exists_seminorm_le_mul_norm d.stableNorm
  -- points at bounded distance from the lattice, also in the norm of `V`
  obtain ⟨r, E, hE0, hE, -⟩ := exists_rounding L
  obtain ⟨D', hD'⟩ := ((isCompact_closedBall (0 : V) E).image
    (d.continuous_dist.comp (Continuous.prodMk_right 0))).bddAbove
  have hr (y : V) : d.dist (r y) y ≤ max D' 0 := by
    have h1 : y - r y ∈ closedBall (0 : V) E := by
      rw [mem_closedBall_zero_iff, norm_sub_rev]; exact hE y
    have h2 := d.dist_add_right (r y).2 0 (y - r y)
    rw [sub_add_cancel, zero_add] at h2
    rw [h2]
    exact (hD' ⟨_, h1, rfl⟩).trans (le_max_left _ _)
  set M := max D' 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨2 * M + |C| + K * (2 * E) + ε * (2 * E), fun x y ↦ ?_⟩
  have h1 : ‖((r x : V) - r y) - (x - y)‖ ≤ 2 * E := by
    have : ((r x : V) - r y) - (x - y) = (r x - x) - (r y - y) := by abel
    rw [this]
    linarith [norm_sub_le ((r x : V) - x) (r y - y), hE x, hE y]
  have h2 : |d.stableNorm ((r x : V) - r y) - d.stableNorm (x - y)| ≤ K * (2 * E) :=
    (abs_sub_map_le_sub _ _ _).trans ((hKN _).trans (mul_le_mul_of_nonneg_left h1 hK.le))
  have h3 : d.dist (r x) (r y) = orbitSeminorm L (d.toSpace 0) (r x - r y) := by
    rw [orbitSeminorm_sub, _root_.dist_comm, toSpace_vadd, toSpace_vadd, add_zero, add_zero]
    rfl
  have h4 : d.stableNorm ((r x : V) - r y) ≤ d.dist (r x) (r y) := by
    rw [h3]; exact stableNorm_le _ (r x - r y)
  have h5 : d.dist (r x) (r y) ≤ d.stableNorm ((r x : V) - r y) + ε * ‖(r x : V) - r y‖ + C := by
    rw [h3]; exact h (r x - r y)
  have h6 : ε * ‖(r x : V) - r y‖ ≤ ε * (‖x - y‖ + 2 * E) := by
    refine mul_le_mul_of_nonneg_left ?_ hε
    linarith [norm_le_norm_add_norm_sub' ((r x : V) - r y) (x - y)]
  have h7 := d.dist_triangle x (r x) y
  have h8 := d.dist_triangle (r x) (r y) y
  have h9 := d.dist_triangle (r x) x (r y)
  have h10 := d.dist_triangle x y (r y)
  have h11 := hr x
  have h12 := hr y
  rw [d.dist_comm x (r x)] at h7
  rw [d.dist_comm y (r y)] at h10
  have h13 := abs_le.1 h2
  have h14 := le_abs_self C
  have h15 := abs_nonneg C
  have h16 : 0 ≤ ε * ‖x - y‖ := by positivity
  have h17 : 0 ≤ ε * (2 * E) := by positivity
  rw [abs_le]
  constructor <;> linarith [h13.1, h13.2]

/-- **A periodic metric and its stable norm are asymptotically equal**: for every `ε > 0` the
difference of `d (x, y)` and the stable norm of `x - y` is at most `ε * ‖x - y‖ + C`. -/
theorem exists_abs_dist_sub_stableNorm_le_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x y : V, |d.dist x y - d.stableNorm (x - y)| ≤ ε * ‖x - y‖ + C :=
  let ⟨_, _, h⟩ := exists_le_stableNorm_add (orbitSeminorm L (d.toSpace 0)) hε
  d.exists_abs_sub_le_aux hε.le h

/-! ### Length metrics -/

section Length

variable [IsLengthSpace d.Space]

/-- **The stable norm of a periodic length metric is a norm**: it is bounded below by a multiple of
the norm of `V`. -/
theorem exists_mul_norm_le_stableNorm : ∃ a : ℝ, 0 < a ∧ ∀ v, a * ‖v‖ ≤ d.stableNorm v :=
  exists_mul_norm_le_stableNorm_orbit (exists_forall_exists_dist_vadd_le (d.toSpace 0))
    (finite_dist_vadd_le (d.toSpace 0))

theorem eq_zero_of_stableNorm_eq_zero {v : V} (hv : d.stableNorm v = 0) : v = 0 := by
  obtain ⟨a, ha, h⟩ := d.exists_mul_norm_le_stableNorm
  have h1 := h v
  rw [hv] at h1
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 ha)

/-- **Theorem of D. Burago**: a periodic length metric on a vector space differs from its stable
norm by a bounded function. (D. Burago, *Periodic metrics*, 1992; for the plane this is Corollary
8.5.13 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001.) -/
theorem exists_abs_dist_sub_stableNorm_le :
    ∃ C : ℝ, ∀ x y : V, |d.dist x y - d.stableNorm (x - y)| ≤ C := by
  obtain ⟨C, -, h⟩ := exists_le_stableNorm_orbit_add_const
    (exists_forall_exists_dist_vadd_le (G := L) (d.toSpace 0)) (finite_dist_vadd_le (d.toSpace 0))
  obtain ⟨C', h'⟩ := d.exists_abs_sub_le_aux (ε := 0) (C := C) le_rfl fun g ↦ by
    rw [zero_mul, add_zero]; exact h g
  exact ⟨C', fun x y ↦ by simpa using h' x y⟩

/-- `d (x, y)` divided by the stable norm of `x - y` tends to `1`: it differs from `1` by at most
`ε` if the stable norm of `x - y` is large. -/
theorem exists_abs_dist_div_stableNorm_sub_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x y : V, R ≤ d.stableNorm (x - y) →
      |d.dist x y / d.stableNorm (x - y) - 1| ≤ ε := by
  obtain ⟨C, h⟩ := d.exists_abs_dist_sub_stableNorm_le
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0 0)
  refine ⟨C / ε + 1, fun x y hxy ↦ ?_⟩
  have h0 : 0 < d.stableNorm (x - y) := lt_of_lt_of_le (by positivity) hxy
  rw [div_sub_one h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0]
  refine (h x y).trans ?_
  rw [← div_le_iff₀' hε]
  linarith

/-- The space of a periodic length metric is proper. -/
theorem properSpace : ProperSpace d.Space := properSpace_of_vadd L d.Space

end Length

/-! ### Translation lengths -/

/-- The **translation length** of `v`: the infimum of the distances `d (x, x + v)`. For a length
metric and `v ∈ L` this is the length of a shortest loop with the rotation vector `v` in the torus
`V / L`. -/
noncomputable def translationLength (v : V) : ℝ := ⨅ x, d.dist x (x + v)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem translationLength_le (x v : V) : d.translationLength v ≤ d.dist x (x + v) :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact d.dist_nonneg _ _⟩ x

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem translationLength_nonneg (v : V) : 0 ≤ d.translationLength v :=
  le_ciInf fun _ ↦ d.dist_nonneg _ _

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
@[simp]
theorem translationLength_zero : d.translationLength 0 = 0 :=
  le_antisymm ((d.translationLength_le 0 0).trans_eq (by rw [add_zero, d.dist_self]))
    (d.translationLength_nonneg 0)

/-- **The infimum is attained.** -/
theorem exists_translationLength_eq (v : V) :
    ∃ x, d.dist x (x + v) = d.translationLength v := by
  obtain ⟨r, E, hE0, hE, -⟩ := exists_rounding L
  have hc : Continuous fun x ↦ d.dist x (x + v) :=
    d.continuous_dist.comp (continuous_id.prodMk (continuous_id.add continuous_const))
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : V) E).exists_isMinOn
    ⟨0, mem_closedBall_self hE0⟩ hc.continuousOn
  refine ⟨x, le_antisymm (le_ciInf fun y ↦ ?_) (d.translationLength_le x v)⟩
  have h1 : y - r y ∈ closedBall (0 : V) E := by
    rw [mem_closedBall_zero_iff, norm_sub_rev]; exact hE y
  refine (hx h1).trans_eq ?_
  have h2 := d.dist_add_right (r y).2 (y - r y) (y - r y + v)
  rw [sub_add_cancel, add_right_comm, sub_add_cancel] at h2
  exact h2.symm

/-- There is a constant `C` such that `d (x, x + v)` is at most the translation length of `v` plus
`C`, for all `x` and all `v ∈ L`. -/
theorem exists_dist_le_translationLength_add :
    ∃ C : ℝ, ∀ x : V, ∀ v ∈ L, d.dist x (x + v) ≤ d.translationLength v + C := by
  obtain ⟨D, hD0, hD⟩ := d.exists_forall_exists_dist_le 0
  refine ⟨4 * D, fun x v hv ↦ ?_⟩
  obtain ⟨y, hy⟩ := d.exists_translationLength_eq v
  obtain ⟨g, hg⟩ := hD x
  obtain ⟨g', hg'⟩ := hD y
  -- move `y` to a point near `x`
  have hu : (g - g' : V) ∈ L := L.sub_mem g.2 g'.2
  set z := y + (g - g' : V) with hz
  have h1 : d.dist z (z + v) = d.translationLength v := by
    rw [← hy, hz, add_right_comm, d.dist_add_right hu]
  have h2 : d.dist x z ≤ 2 * D := by
    have h3 := d.dist_add_right hu (0 + g') y
    have h4 : 0 + (g' : V) + (g - g') = 0 + g := by abel
    rw [h4, ← hz] at h3
    have h5 := d.dist_triangle x (0 + g) z
    rw [d.dist_comm x (0 + g)] at h5
    linarith
  have h3 := d.dist_triangle x z (x + v)
  have h4 := d.dist_triangle z (z + v) (x + v)
  rw [d.dist_add_right hv, d.dist_comm z x] at h4
  linarith

theorem stableNorm_le_translationLength {v : V} (hv : v ∈ L) :
    d.stableNorm v ≤ d.translationLength v :=
  le_ciInf fun x ↦ d.stableNorm_le_dist x hv

theorem translationLength_nsmul_le {v : V} (hv : v ∈ L) (n : ℕ) :
    d.translationLength (n • v) ≤ n * d.translationLength v := by
  obtain ⟨x, hx⟩ := d.exists_translationLength_eq v
  have h := map_nsmul_le (orbitSeminorm L (d.toSpace x)) n ⟨v, hv⟩
  rw [orbitSeminorm_toSpace, orbitSeminorm_toSpace, hx] at h
  exact (d.translationLength_le x (n • v)).trans h

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem translationLength_neg {v : V} (hv : v ∈ L) :
    d.translationLength (-v) = d.translationLength v := by
  have h (v : V) (hv : v ∈ L) : d.translationLength (-v) ≤ d.translationLength v :=
    le_ciInf fun x ↦ (d.translationLength_le (x + v) (-v)).trans_eq (by
      rw [add_neg_cancel_right, d.dist_comm])
  exact le_antisymm (h v hv) (by simpa using h (-v) (L.neg_mem hv))

/-- The translation lengths of `n • v`, divided by `n`, tend to the stable norm of `v ∈ L`. -/
theorem tendsto_translationLength_nsmul_div {v : V} (hv : v ∈ L) :
    Tendsto (fun n : ℕ ↦ d.translationLength (n • v) / n) atTop (𝓝 (d.stableNorm v)) := by
  obtain ⟨C, hC⟩ := d.exists_dist_le_translationLength_add
  have h1 := (d.tendsto_dist_nsmul_div 0 hv).sub (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 (d.tendsto_dist_nsmul_div 0 hv)
    (fun n ↦ ?_) fun n ↦ div_le_div_of_nonneg_right (d.translationLength_le _ _) n.cast_nonneg
  change d.dist 0 (0 + n • v) / n - C / n ≤ d.translationLength (n • v) / n
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  linarith [hC 0 (n • v) (L.nsmul_mem hv n)]

end PeriodicMetric

end TopComb.PeriodicMetrics
