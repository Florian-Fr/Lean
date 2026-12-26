module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# The injectivity radius at a point

The injectivity radius `injectivityRadius I M p` of a Riemannian manifold at a point `p` is the
supremum of the radii `r` such that the exponential map `exp_p` is defined on the ball of radius
`r` about `0` in the tangent space at `p` and is a diffeomorphism from this ball to its image. It is
an element of `[0, ∞]`.

## Main results

* `isNormalDomain_ball_iff`: for `0 < r` the exponential map is a diffeomorphism from the ball of
  radius `r` to its image if and only if `r` is at most the injectivity radius; in particular the
  supremum is attained.
* `injectivityRadius_pos` and `exists_pos_forall_le_injectivityRadius`: the injectivity radius is
  positive, and on a compact set it has a positive lower bound.
* `dist_eq_of_isGeodesicCurveOn`: a geodesic is a shortest path from `γ s` to `γ t` if its length is
  less than the injectivity radius at `γ s`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.2.
-/

@[expose] public section

open Bundle Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Topological

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {p : M} {r : ℝ}

variable (I M) in
/-- The **injectivity radius** at `p`: the supremum of the radii `r` for which the exponential map
at `p` is defined on the open ball of radius `r` about the origin of the tangent space and is a
diffeomorphism from this ball to its image. -/
def injectivityRadius (p : M) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : IsNormalDomain I M p (ball 0 r)), ENNReal.ofReal r

theorem _root_.TauCeti.Manifold.IsNormalDomain.ofReal_le_injectivityRadius
    (h : IsNormalDomain I M p (ball 0 r)) : ENNReal.ofReal r ≤ injectivityRadius I M p :=
  le_iSup₂_of_le r h le_rfl

theorem lt_injectivityRadius_iff {c : ℝ≥0∞} : c < injectivityRadius I M p ↔
    ∃ r : ℝ, IsNormalDomain I M p (ball 0 r) ∧ c < ENNReal.ofReal r := by
  simp only [injectivityRadius, lt_iSup_iff, exists_prop]

/-- A ball whose radius is less than the injectivity radius is a normal domain. -/
theorem isNormalDomain_ball_of_lt (hr : 0 < r) (h : ENNReal.ofReal r < injectivityRadius I M p) :
    IsNormalDomain I M p (ball 0 r) := by
  obtain ⟨R, hR, hrR⟩ := lt_injectivityRadius_iff.1 h
  exact hR.ball (ball_subset_ball ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).1 hrR).le) hr

/-- **The supremum in the definition of the injectivity radius is attained**: for `0 < r` the
exponential map is a diffeomorphism from the ball of radius `r` to its image if and only if `r` is
at most the injectivity radius. -/
theorem isNormalDomain_ball_iff (hr : 0 < r) :
    IsNormalDomain I M p (ball 0 r) ↔ ENNReal.ofReal r ≤ injectivityRadius I M p := by
  refine ⟨fun h ↦ h.ofReal_le_injectivityRadius, fun h ↦ ?_⟩
  have key : ∀ s < r, ∃ t, s < t ∧ IsNormalDomain I M p (ball 0 t) := fun s hs ↦ by
    have h1 : ENNReal.ofReal (max s 0) < injectivityRadius I M p :=
      ((ENNReal.ofReal_lt_ofReal_iff hr).2 (max_lt hs hr)).trans_le h
    obtain ⟨t, ht, hst⟩ := lt_injectivityRadius_iff.1 h1
    exact ⟨t, (le_max_left _ _).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)).1 hst), ht⟩
  have mem {v : TangentSpace I p} {t : ℝ} (h : ‖v‖ < t) : v ∈ ball (0 : TangentSpace I p) t :=
    mem_ball_zero_iff.2 h
  refine ⟨isOpen_ball, mem_ball_self hr, (convex_ball _ _).starConvex (mem_ball_self hr),
    fun v hv ↦ ?_, fun v hv w hw hvw ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨t, hvt, ht⟩ := key _ (mem_ball_zero_iff.1 hv)
    exact ht.subset_expDomain (mem hvt)
  · obtain ⟨t, hvt, ht⟩ := key _ (max_lt (mem_ball_zero_iff.1 hv) (mem_ball_zero_iff.1 hw))
    exact ht.injOn (mem ((le_max_left _ _).trans_lt hvt)) (mem ((le_max_right _ _).trans_lt hvt))
      hvw
  · obtain ⟨t, hvt, ht⟩ := key _ (mem_ball_zero_iff.1 v.2)
    exact ht.isLocalDiffeomorphOn ⟨v, mem hvt⟩

/-- The exponential map is a diffeomorphism from the ball whose radius is the injectivity radius to
its image, if this radius is finite. -/
theorem isNormalDomain_ball_toReal (h0 : injectivityRadius I M p ≠ 0)
    (h : injectivityRadius I M p ≠ ⊤) :
    IsNormalDomain I M p (ball 0 (injectivityRadius I M p).toReal) :=
  (isNormalDomain_ball_iff (ENNReal.toReal_pos h0 h)).2 (ENNReal.ofReal_toReal h).le

variable [I.Boundaryless] [T2Space M]

variable (I M) in
/-- The injectivity radius is positive. -/
theorem injectivityRadius_pos (p : M) : 0 < injectivityRadius I M p := by
  obtain ⟨r, hr, h⟩ := exists_isNormalDomain_ball (I := I) p
  exact (ENNReal.ofReal_pos.2 hr).trans_le h.ofReal_le_injectivityRadius

/-- **On a compact set the injectivity radius has a positive lower bound.** The same bound holds on
a neighbourhood of the compact set. -/
theorem exists_pos_forall_le_injectivityRadius {K : Set M} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
      ∀ q ∈ U, ENNReal.ofReal r ≤ injectivityRadius I M q := by
  obtain ⟨r, hr, U, hU, hKU, h⟩ :=
    hK.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I)
  exact ⟨r, hr, U, hU, hKU, fun q hq ↦ (h q hq).ofReal_le_injectivityRadius⟩

/-- The infimum of the injectivity radii at the points of a compact set is not zero. -/
theorem iInf_injectivityRadius_pos {K : Set M} (hK : IsCompact K) :
    0 < ⨅ p ∈ K, injectivityRadius I M p := by
  obtain ⟨r, hr, U, -, hKU, h⟩ := exists_pos_forall_le_injectivityRadius (I := I) hK
  exact (ENNReal.ofReal_pos.2 hr).trans_le (le_iInf₂ fun q hq ↦ h q (hKU hq))

/-- A geodesic is given by the exponential map at any of its points. -/
theorem riemannianExp_sub_smul_curveVelocity {γ : ℝ → M} {a b s t : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Ioo a b)) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    riemannianExp I M (γ s) ((t - s) • curveVelocity I γ s) = γ t := by
  rw [riemannianExp_smul, hγ.maximalGeodesic_sub_eq hs ht]

end Topological

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {γ : ℝ → M} {a b s t r : ℝ}

/-- **A geodesic is a shortest path between two of its points** if its length between them is less
than the radius of a ball on which the exponential map at one of the points is a diffeomorphism. -/
theorem dist_eq_of_isGeodesicCurveOn (hγ : IsGeodesicCurveOn I γ (Ioo a b)) (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (h : IsNormalDomain I M (γ s) (ball 0 r))
    (hr : |t - s| * ‖curveVelocity I γ s‖ < r) :
    dist (γ s) (γ t) = |t - s| * ‖curveVelocity I γ s‖ := by
  have h1 : ‖(t - s) • curveVelocity I γ s‖ = |t - s| * ‖curveVelocity I γ s‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have h2 := h.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 (h1 ▸ hr))
  rwa [riemannianExp_sub_smul_curveVelocity hγ hs ht, h1] at h2

end Metric

end TopComb.RiemannianMetrics
