module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import TopComb.Riemannian.Convexity
public import TopComb.Riemannian.Jung.Rauch
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Geometry.Manifold.Algebra.Quotient

/-!
# The flat torus

The flat torus `Tⁿ = S¹ × ⋯ × S¹` of Example 7.5 of arXiv:2309.16648 (H. Adams, F. Frick,
S. Majhi, N. McBride), each circle of circumference `2π`, as a closed Riemannian manifold in the
sense used in that paper: `TopComb.FlatTorus n` is the quotient `ℝⁿ / 2π ℤⁿ` (TauCeti's quotient
manifold of a normed space by a discrete submodule), with the Riemannian metric descended from the
Euclidean metric of `ℝⁿ` (TauCeti's `Bundle.ContMDiffRiemannianMetric.descend`) and with its
Riemannian distance as metric (`TauCeti.MetricSpace.ofRiemannianMetric`), so that it carries the
instances `IsRiemannianManifold`, `CompactSpace` and `ConnectedSpace`.

The projection `ℝⁿ → Tⁿ` is a local Riemannian isometry. Since the exponential maps commute with
it and `exp_x v = x + v` on `ℝⁿ`, every distance `d(x̄, q)` is the length of a lift `x + w` of
`q` (`exists_mk_add_eq`); together with `d(x̄, ȳ) ≤ ‖x - y‖` this identifies the distance with the
quotient distance `min_{l ∈ 2π ℤⁿ} ‖x - y + l‖` (`dist_mk_mk`), and shows that the projection is
isometric up to distance `π`. Hence segments of length `< π` are unique, balls of radius `≤ π/2`
are geodesically convex, and a ball of radius `s ∈ (π/2, π]` contains two points whose segment
passes through a point at distance `π` from the centre.

## Main results

* `TopComb.FlatTorus.dist_mk_mk`: the distance of `Tⁿ` is the quotient distance.
* `TopComb.FlatTorus.convexityRadius_eq`: `ρ(Tⁿ) = π/2` for `n ≥ 1`.
* `TopComb.FlatTorus.sectionalCurvature_eq_zero`: the sectional curvatures of `Tⁿ` are `0`
  (pulled back along the local isometry from `ℝⁿ`, TauCeti's
  `TauCeti.IsLocalRiemannianIsometry.sectionalCurvature_mfderiv`).
-/

@[expose] public section

open Bundle Set Metric Module
open scoped ContDiff Manifold Topology ENNReal Real

noncomputable section

namespace TopComb.FlatTorus

variable (n : ℕ)

/-- The lattice `2π ℤⁿ` in `ℝⁿ`. -/
def lattice : Submodule ℤ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i, ∃ k : ℤ, x i = 2 * π * k}
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]; ring⟩
  zero_mem' i := ⟨0, by simp⟩
  smul_mem' c x hx i := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨c * a, by simp [ha, zsmul_eq_mul]; ring⟩

variable {n}

/-- Membership in the lattice: every coordinate lies in `2π ℤ`. -/
theorem mem_lattice {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lattice n ↔ ∀ i, ∃ k : ℤ, x i = 2 * π * k :=
  Iff.rfl

/-- A nonzero point of the lattice has norm at least `2π`. -/
theorem two_mul_pi_le_norm {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lattice n) (h0 : x ≠ 0) :
    2 * π ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact h0 (PiLp.ext fun i ↦ by simpa using h i)
  obtain ⟨k, hk⟩ := hx i
  have hk0 : k ≠ 0 := by rintro rfl; simp [hk] at hi
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
  calc 2 * π = 2 * π * 1 := (mul_one _).symm
    _ ≤ 2 * π * |(k : ℝ)| := by gcongr
    _ = ‖x i‖ := by rw [hk, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    _ ≤ ‖x‖ := PiLp.norm_apply_le x i

/-- A point of the lattice of norm less than `2π` is `0`. -/
theorem eq_zero_of_mem_lattice {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lattice n)
    (h : ‖x‖ < 2 * π) : x = 0 := by
  by_contra h0
  exact (two_mul_pi_le_norm hx h0).not_gt h

/-- The lattice is discrete. -/
instance instDiscreteTopologyLattice : DiscreteTopology (lattice n) :=
  DiscreteTopology.of_forall_le_dist Real.two_pi_pos fun x y hxy ↦ by
    change 2 * π ≤ dist (x : EuclideanSpace ℝ (Fin n)) y
    rw [dist_eq_norm]
    exact two_mul_pi_le_norm (sub_mem x.2 y.2) (sub_ne_zero.2 fun h ↦ hxy (Subtype.ext h))

end TopComb.FlatTorus

open TopComb.FlatTorus in
/-- The flat torus `Tⁿ = ℝⁿ / 2π ℤⁿ`, the product of `n` circles of circumference `2π`, as the
quotient manifold of `ℝⁿ` (TauCeti's quotient by a discrete submodule). Its Riemannian metric and
its distance are introduced below. -/
abbrev TopComb.FlatTorus (n : ℕ) :=
  AddAction.orbitRel.Quotient (lattice n) (EuclideanSpace ℝ (Fin n))

namespace TopComb.FlatTorus

variable {n : ℕ}

/-- The covering projection `ℝⁿ → Tⁿ`. -/
abbrev mk : EuclideanSpace ℝ (Fin n) → FlatTorus n :=
  Quotient.mk (AddAction.orbitRel (lattice n) (EuclideanSpace ℝ (Fin n)))

/-- The projection `ℝⁿ → Tⁿ` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (n := n)) :=
  Quotient.mk_surjective

/-- Two points of `ℝⁿ` have the same image in `Tⁿ` if and only if they differ by a point of the
lattice. -/
theorem mk_eq_mk_iff {x y : EuclideanSpace ℝ (Fin n)} : mk x = mk y ↔ x - y ∈ lattice n := by
  rw [Quotient.eq, AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨l, hl⟩
    rw [Submodule.vadd_def, vadd_eq_add] at hl
    rw [← hl, add_sub_cancel_right]
    exact l.2
  · intro h
    exact ⟨⟨x - y, h⟩, by rw [Submodule.vadd_def, vadd_eq_add, sub_add_cancel]⟩

/-- Translation by a point of the lattice does not change the image in `Tⁿ`. -/
theorem mk_add_of_mem {x l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ lattice n) : mk (x + l) = mk x :=
  mk_eq_mk_iff.2 (by rwa [add_sub_cancel_left])

/-- `Tⁿ` is compact: the cube `[0, 2π]ⁿ` meets every orbit. -/
instance instCompactSpace : CompactSpace (FlatTorus n) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  refine TauCeti.AddAction.compactSpace_orbitRelQuotient_of_isCompact
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).image
      e.continuous) fun x ↦ ?_
  refine ⟨⟨-e (fun i ↦ 2 * π * ⌊x i / (2 * π)⌋), neg_mem fun i ↦ ⟨⌊x i / (2 * π)⌋, rfl⟩⟩,
    ⟨fun i ↦ x i - 2 * π * ⌊x i / (2 * π)⌋, fun i _ ↦ ?_, ?_⟩⟩
  · constructor
    · have := Int.floor_le (x i / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at this
      linarith
    · have := Int.lt_floor_add_one (x i / (2 * π))
      rw [div_lt_iff₀ Real.two_pi_pos] at this
      linarith
  · ext i
    simp [Submodule.vadd_def, e]
    ring

/-! ### The flat metric -/

/-- The Euclidean metric of `ℝⁿ` is compatible with the projection `ℝⁿ → Tⁿ`: the derivative of
the projection is the same at all representatives of a point. -/
theorem inner_eq_of_mk_eq (x x' : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
    (v' w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x') (hx : mk x = mk x')
    (hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) mk x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) mk x' v')
    (hw : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) mk x w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) mk x' w') :
    (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).inner x v w =
      (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).inner x' v' w' := by
  have hinj := ((TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (n := 1) (G := lattice n)).isInvertible_mfderiv one_ne_zero x').injective
  have hv' : v = v' := hinj ((Submodule.mfderiv_orbitRelQuotient_mk_eq hx v).symm.trans hv)
  have hw' : w = w' := hinj ((Submodule.mfderiv_orbitRelQuotient_mk_eq hx w).symm.trans hw)
  subst hv' hw'
  rfl

variable (n) in
/-- The flat Riemannian metric of `Tⁿ`, descended from the Euclidean metric of `ℝⁿ`. -/
def flatMetric : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ω
    (EuclideanSpace ℝ (Fin n))
    (fun x : FlatTorus n ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).descend
    TauCeti.isLocalDiffeomorph_addQuotientMk mk_surjective inner_eq_of_mk_eq

/-- The flat metric as the Riemannian metric of `Tⁿ`. -/
instance instRiemannianBundle : RiemannianBundle
    (fun x : FlatTorus n ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  ⟨(flatMetric n).toRiemannianMetric⟩

/-- The flat metric is smooth. -/
instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    (EuclideanSpace ℝ (Fin n))
    (fun x : FlatTorus n ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  ⟨⟨(flatMetric n).inner, (flatMetric n).contMDiff.of_le le_top, fun _ _ _ ↦ rfl⟩⟩

/-- The flat metric is continuous. -/
instance instIsContinuousRiemannianBundle : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : FlatTorus n ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (n := ∞)

/-- The metric of `Tⁿ` is its Riemannian distance. -/
instance instMetricSpace : MetricSpace (FlatTorus n) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n)

/-- The distance of `Tⁿ` is the Riemannian distance of the flat metric. -/
instance instIsRiemannianManifold :
    IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n) :=
  inferInstance

/-! ### The projection `ℝⁿ → Tⁿ` -/

/-- The projection `ℝⁿ → Tⁿ` is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_mk :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (mk (n := n)) where
  contMDiff := TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff
  isInvertible_mfderiv x :=
    (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := 1)
      (G := lattice n)).isInvertible_mfderiv one_ne_zero x
  inner_mfderiv x v w :=
    (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).descend_inner_mfderiv
      TauCeti.isLocalDiffeomorph_addQuotientMk mk_surjective inner_eq_of_mk_eq x v w

/-- The differential of the projection `ℝⁿ → Tⁿ` preserves norms. -/
theorem norm_mfderiv_mk (x : EuclideanSpace ℝ (Fin n))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) mk x v‖ =
      ‖NormedSpace.fromTangentSpace x v‖ := by
  rw [← norm_tangentSpace_vectorSpace, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    isLocalRiemannianIsometry_mk.inner_mfderiv]

/-- The projection `ℝⁿ → Tⁿ` does not increase distances. -/
theorem dist_mk_le (x y : EuclideanSpace ℝ (Fin n)) : dist (mk x) (mk y) ≤ dist x y := by
  have h := TauCeti.Manifold.riemannianEDist_le_mul
    (isLocalRiemannianIsometry_mk.contMDiff.of_le (by simp)) (C := 1) one_ne_zero
    (fun x v ↦ by rw [norm_mfderiv_mk, ← norm_tangentSpace_vectorSpace, NNReal.coe_one,
      one_mul]) x y
  rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out, ← IsRiemannianManifold.out] at h
  rw [dist_edist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top x y) h

/-- **Lifting distances.** For `x ∈ ℝⁿ` and `q ∈ Tⁿ` there is `w ∈ ℝⁿ` with `x + w` over `q` and
`‖w‖ = d(x̄, q)`. -/
theorem exists_mk_add_eq (x : EuclideanSpace ℝ (Fin n)) (q : FlatTorus n) :
    ∃ w : EuclideanSpace ℝ (Fin n), mk (x + w) = q ∧ ‖w‖ = dist (mk x) q := by
  obtain ⟨v, hv, hvn⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
    (TauCeti.Manifold.expDomain_eq_univ_of_compactSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (mk x)) q
  obtain ⟨u, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective x v
  rw [isLocalRiemannianIsometry_mk.riemannianExp_mfderiv
    (TauCeti.Manifold.isGeodesicallyCompleteAt_model_space x),
    TauCeti.Manifold.riemannianExp_model_space] at hv
  refine ⟨NormedSpace.fromTangentSpace x u, hv, ?_⟩
  rw [← hvn, norm_mfderiv_mk]

/-- Up to `π`, the projection `ℝⁿ → Tⁿ` preserves distances. -/
theorem dist_mk_eq {x y : EuclideanSpace ℝ (Fin n)} (h : dist x y ≤ π) :
    dist (mk x) (mk y) = dist x y := by
  refine le_antisymm (dist_mk_le x y) ?_
  obtain ⟨w, hw, hwn⟩ := exists_mk_add_eq x (mk y)
  have hl : x + w - y ∈ lattice n := mk_eq_mk_iff.1 hw
  have hd := dist_mk_le x y
  rw [dist_eq_norm] at h hd ⊢
  by_cases h0 : x + w - y = 0
  · rw [← hwn, show x - y = -w by rw [← sub_eq_zero, ← h0]; abel, norm_neg]
  · have h2 := two_mul_pi_le_norm hl h0
    have : ‖x + w - y‖ ≤ ‖x - y‖ + ‖w‖ := by
      rw [show x + w - y = (x - y) + w by abel]; exact norm_add_le _ _
    linarith

/-- The segment `t ↦ x + t v` of length at most `π` projects to a metric segment of `Tⁿ`. -/
theorem isMetricSegment_mk {x v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ π) :
    IsMetricSegment (fun t : unitInterval ↦ mk (x + (t : ℝ) • v)) (mk x) (mk (x + v)) := by
  have hd (s t : unitInterval) : dist (x + (s : ℝ) • v) (x + (t : ℝ) • v) =
      |(s : ℝ) - t| * ‖v‖ := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hle (s t : unitInterval) : |(s : ℝ) - t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have hxy : dist (mk x) (mk (x + v)) = ‖v‖ := by
    have := hd 0 1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_smul, add_zero, one_smul, zero_sub,
      abs_neg, abs_one, one_mul] at this
    rw [dist_mk_eq (this ▸ hv), this]
  refine ⟨by simp, by simp, fun s t ↦ ?_⟩
  rw [hxy, dist_mk_eq, hd]
  rw [hd]
  calc |(s : ℝ) - t| * ‖v‖ ≤ 1 * ‖v‖ := by gcongr; exact hle s t
    _ ≤ π := by rw [one_mul]; exact hv

/-- **Uniqueness of segments.** A metric segment of `Tⁿ` from `x̄` to `x̄ + v̄` with `‖v‖ < π` is
the projection of the segment from `x` to `x + v`. -/
theorem eq_of_isMetricSegment {x v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < π)
    {γ : unitInterval → FlatTorus n} (hγ : IsMetricSegment γ (mk x) (mk (x + v))) :
    γ = fun t : unitInterval ↦ mk (x + (t : ℝ) • v) := by
  have hxy : dist (mk x) (mk (x + v)) = ‖v‖ := by
    rw [dist_mk_eq (by rw [dist_self_add_right]; exact hv.le), dist_self_add_right]
  funext t
  have h0 := hγ.2.2 0 t
  have h1 := hγ.2.2 t 1
  rw [hγ.1, hxy] at h0
  rw [hγ.2.1, hxy] at h1
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_sub, abs_neg] at h0 h1
  rw [abs_of_nonneg t.2.1] at h0
  rw [abs_of_nonpos (by linarith [t.2.2]), neg_sub] at h1
  obtain ⟨w, hw, hwn⟩ := exists_mk_add_eq x (γ t)
  obtain ⟨w', hw', hwn'⟩ := exists_mk_add_eq (x + w) (mk (x + v))
  rw [hw, h1] at hwn'
  rw [h0] at hwn
  have hl : x + w + w' - (x + v) ∈ lattice n := mk_eq_mk_iff.1 hw'
  have hl0 : x + w + w' - (x + v) = 0 := by
    refine eq_zero_of_mem_lattice hl ?_
    rw [show x + w + w' - (x + v) = w + w' - v by abel]
    calc ‖w + w' - v‖ ≤ ‖w‖ + ‖w'‖ + ‖v‖ := (norm_sub_le _ _).trans
          (by gcongr; exact norm_add_le _ _)
      _ = 2 * ‖v‖ := by rw [hwn, hwn']; ring
      _ < 2 * π := by gcongr
  have hw'' : w' = v - w := by
    rw [← sub_eq_zero, ← hl0]; abel
  have hwt : w = AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin n)) v (t : ℝ) := by
    refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
    · rw [dist_zero_left, dist_zero_left, hwn]
    · rw [dist_zero_left, dist_eq_norm, ← norm_neg, neg_sub, ← hw'', hwn']
  rw [← hw, hwt, AffineMap.lineMap_apply_module, smul_zero, zero_add]

/-- **The distance of `Tⁿ`** is the quotient distance: `d(x̄, ȳ) = min_{l ∈ 2π ℤⁿ} ‖x - y + l‖`,
so `Tⁿ` is isometric to the `ℓ²` product of its circle factors (the infimum splits over
coordinates). -/
theorem dist_mk_mk (x y : EuclideanSpace ℝ (Fin n)) :
    dist (mk x) (mk y) = ⨅ l : lattice n, ‖x - y + l‖ := by
  refine le_antisymm (le_ciInf fun l ↦ ?_) ?_
  · rw [← mk_add_of_mem (x := y) (neg_mem l.2)]
    refine (dist_mk_le _ _).trans_eq ?_
    rw [dist_eq_norm, sub_add_eq_sub_sub, sub_neg_eq_add]
  · obtain ⟨w, hw, hwn⟩ := exists_mk_add_eq x (mk y)
    have hl : -(x + w - y) ∈ lattice n := neg_mem (mk_eq_mk_iff.1 hw)
    refine (ciInf_le ⟨0, ?_⟩ ⟨_, hl⟩).trans_eq ?_
    · rintro _ ⟨l, rfl⟩; exact norm_nonneg _
    · rw [← hwn, show x - y + -(x + w - y) = -w by abel, norm_neg]

/-! ### The convexity radius -/

/-- Every open ball of radius at most `π/2` in `Tⁿ` is geodesically convex. -/
theorem geodesicallyConvex_ball (p : FlatTorus n) {s : ℝ} (hs : s ≤ π / 2) :
    GeodesicallyConvex (ball p s) := by
  obtain ⟨p, rfl⟩ := mk_surjective p
  intro a ha b hb
  obtain ⟨u, rfl, hu⟩ := exists_mk_add_eq p a
  obtain ⟨u', rfl, hu'⟩ := exists_mk_add_eq p b
  rw [mem_ball, dist_comm, ← hu] at ha
  rw [mem_ball, dist_comm, ← hu'] at hb
  have hv : ‖u' - u‖ < π := (norm_sub_le _ _).trans_lt (by linarith)
  have hb' : mk (p + u') = mk ((p + u) + (u' - u)) := by congr 1; abel
  rw [hb']
  refine ⟨⟨_, isMetricSegment_mk hv.le, fun γ hγ ↦ eq_of_isMetricSegment hv hγ⟩,
    fun γ hγ t ↦ ?_⟩
  rw [eq_of_isMetricSegment hv hγ, mem_ball]
  refine (dist_mk_le _ _).trans_lt ?_
  rw [dist_eq_norm, show p + u + (t : ℝ) • (u' - u) - p = (1 - (t : ℝ)) • u + (t : ℝ) • u' by
    rw [smul_sub, sub_smul, one_smul]; abel]
  have := convex_ball (0 : EuclideanSpace ℝ (Fin n)) s (mem_ball_zero_iff.2 ha)
    (mem_ball_zero_iff.2 hb) (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  exact mem_ball_zero_iff.1 this

/-- `π/2 ≤ ρ(Tⁿ)`. -/
theorem ofReal_pi_div_two_le_convexityRadius :
    ENNReal.ofReal (π / 2) ≤ convexityRadius (FlatTorus n) := by
  unfold convexityRadius
  exact le_iSup₂_of_le (f := fun r _ ↦ r) (ENNReal.ofReal (π / 2))
    (fun p s _ hlt ↦ geodesicallyConvex_ball p
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt).le) le_rfl

/-- `ρ(Tⁿ) ≤ π/2` for `n ≥ 1`: for `π/2 < s ≤ π`, the points `a e₁` and `-a e₁` with
`π/2 < a < s` lie in the ball of radius `s` about `0`, and the midpoint of their segment (through
the lattice translate `(2π - a) e₁`) is `π e₁`, at distance `π` from `0`. -/
theorem convexityRadius_le (hn : 1 ≤ n) :
    convexityRadius (FlatTorus n) ≤ ENNReal.ofReal (π / 2) := by
  unfold convexityRadius
  refine iSup₂_le fun r hr ↦ ?_
  by_contra! hlt
  obtain ⟨s', _, hs'1, hs'2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hs' : π / 2 < s' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hs'1
  set s := min s' π
  have hs : π / 2 < s := lt_min hs' (by linarith [Real.pi_pos])
  have hsπ : s ≤ π := min_le_right _ _
  have hsr : ENNReal.ofReal s < r := (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hs'2
  have hconv := hr (mk 0) s (by linarith [Real.pi_pos]) hsr
  set a := (π / 2 + s) / 2
  have ha : π / 2 < a := by simp only [a]; linarith
  have has : a < s := by simp only [a]; linarith
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hnorm (c : ℝ) (hc : 0 ≤ c) : ‖c • e‖ = c := by
    have he : ‖e‖ = 1 := by simp [e]
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg hc]
  have hlat : (2 * π) • e ∈ lattice n := fun i ↦ ⟨if i = ⟨0, hn⟩ then 1 else 0, by
    by_cases h : i = ⟨0, hn⟩ <;> simp [e, h]⟩
  have hx : mk (a • e) ∈ ball (mk 0) s := by
    rw [mem_ball]
    refine (dist_mk_le _ _).trans_lt ?_
    rw [dist_zero_right, hnorm a (by linarith [Real.pi_pos])]
    exact has
  have hy : mk (a • e + (2 * π - 2 * a) • e) ∈ ball (mk 0) s := by
    have : a • e + (2 * π - 2 * a) • e = -(a • e) + (2 * π) • e := by
      rw [← add_smul, ← neg_smul, ← add_smul]; congr 1; ring
    rw [this, mk_add_of_mem hlat, mem_ball]
    refine (dist_mk_le _ _).trans_lt ?_
    rw [dist_zero_right, norm_neg, hnorm a (by linarith [Real.pi_pos])]
    exact has
  have hseg := isMetricSegment_mk (x := a • e) (v := (2 * π - 2 * a) • e)
    (by rw [hnorm _ (by linarith)]; linarith)
  have hmid := (hconv _ hx _ hy).2 _ hseg ⟨1 / 2, by constructor <;> norm_num⟩
  have hπe : a • e + (1 / 2 : ℝ) • (2 * π - 2 * a) • e = π • e := by
    rw [smul_smul, ← add_smul]; congr 1; ring
  simp only [hπe, mem_ball] at hmid
  rw [dist_mk_eq (by rw [dist_zero_right, hnorm Real.pi Real.pi_pos.le]), dist_zero_right,
    hnorm Real.pi Real.pi_pos.le] at hmid
  linarith

/-- **The convexity radius of the flat torus** (Example 7.5 of arXiv:2309.16648):
`ρ(Tⁿ) = π/2` for `n ≥ 1`. -/
theorem convexityRadius_eq (hn : 1 ≤ n) :
    convexityRadius (FlatTorus n) = ENNReal.ofReal (π / 2) :=
  le_antisymm (convexityRadius_le hn) ofReal_pi_div_two_le_convexityRadius

/-! ### Curvature -/

open CovariantDerivative in
/-- The flat torus has sectional curvature `0`. -/
theorem sectionalCurvature_eq_zero (x : FlatTorus n)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection _) x u v = 0 := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (EuclideanSpace ℝ (Fin n))
      (fun z : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z) :=
    IsContMDiffRiemannianBundle.of_le le_top
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨u, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective x u
  obtain ⟨v, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective x v
  rw [isLocalRiemannianIsometry_mk.sectionalCurvature_mfderiv, sectionalCurvature_apply,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp

/-- The sectional curvatures of the flat torus are at most `0`. -/
theorem sectionalCurvatureLE_zero :
    SectionalCurvatureLE 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n) 0 :=
  fun x u v _ ↦ (sectionalCurvature_eq_zero x u v).le

end TopComb.FlatTorus
