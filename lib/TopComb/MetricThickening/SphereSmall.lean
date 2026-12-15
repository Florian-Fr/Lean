module

public import TopComb.MetricThickening.SphereMean
public import TopComb.MetricThickening.Isometry
public import TopComb.MetricThickening.LinearHomotopy
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-!
# Spherical metric thickenings at scales at most `π/2`

The normalized barycenter and Dirac inclusion are inverse up to homotopy for the closed
Vietoris–Rips metric thickening of a sphere at every scale `0 ≤ r ≤ π/2`. The homotopy
contracts a law linearly to the Dirac mass at its normalized barycenter. Its support remains within
diameter `r` by the estimate of Proposition 5.3 of arXiv:1706.04876.

The result is stated for angular unit spheres in finite-dimensional real inner product spaces,
and for `GeoSphere d` as used in Section 3 of arXiv:2106.14677. Isometries induce isometric
equivalences of metric thickenings, which identifies these two models of the sphere.
-/

noncomputable section

open scoped ContinuousMap

namespace TopComb.MetricThickening

open Discontinuity Real

variable {r : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The support of a spherical law and its normalized barycenter have common diameter at most
`r ≤ π/2`, as in Proposition 5.3 of arXiv:1706.04876. -/
theorem compatible_dirac_normalizedBarycenter (hdim : 0 < Module.finrank ℝ E)
    (hr0 : 0 ≤ r) (hr : r ≤ π / 2) (μ : MetricThickening (AngSphere E) r) :
    Compatible μ (dirac hr0
      (normalizedBarycenter hdim (hr.trans_lt (half_pi_lt_arccos_neg_inv_finrank hdim)) μ)) := by
  classical
  let g := normalizedBarycenter hdim
    (hr.trans_lt (half_pi_lt_arccos_neg_inv_finrank hdim))
  have hx (x : AngSphere E) (hx : x ∈ μ.weights.support) : dist x (g μ) ≤ r :=
    dist_normalize_barycenter_le μ hr
      (barycenter_ne_zero hdim (hr.trans_lt (half_pi_lt_arccos_neg_inv_finrank hdim)) μ) hx
  intro x hx' y hy'
  simp only [weights_dirac, Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
    Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at hx' hy'
  rcases hx' with hx' | rfl <;> rcases hy' with hy' | rfl
  · exact μ.dist_le x hx' y hy'
  · exact hx x hx'
  · simpa only [dist_comm] using hx y hy'
  · simpa only [dist_self] using hr0

/-- The closed metric thickening of an angular unit sphere at `0 ≤ r ≤ π/2` is homotopy
equivalent to that sphere by normalized barycenter and Dirac inclusion. This is the small-scale
case of Proposition 5.3 of arXiv:1706.04876, including the zero-scale convention. -/
def sphereHomotopyEquiv (hdim : 0 < Module.finrank ℝ E) (hr0 : 0 ≤ r) (hr : r ≤ π / 2) :
    MetricThickening (AngSphere E) r ≃ₕ AngSphere E := by
  let g := normalizedBarycenter hdim
    (hr.trans_lt (half_pi_lt_arccos_neg_inv_finrank hdim))
  let i : C(AngSphere E, MetricThickening (AngSphere E) r) :=
    ⟨dirac hr0, (isometry_dirac hr0).continuous⟩
  have hgi : g.comp i = ContinuousMap.id _ := by
    ext1 x
    exact normalizedBarycenter_dirac hdim
      (hr.trans_lt (half_pi_lt_arccos_neg_inv_finrank hdim)) hr0 x
  exact
    { toFun := g
      invFun := i
      left_inv := ⟨(linearHomotopy (ContinuousMap.id _) (i.comp g)
        (compatible_dirac_normalizedBarycenter hdim hr0 hr)).symm⟩
      right_inv := by rw [hgi] }

/-- The normalized-barycenter homotopy equivalence uses the Dirac inclusion as its inverse. -/
@[simp] theorem sphereHomotopyEquiv_invFun (hdim : 0 < Module.finrank ℝ E)
    (hr0 : 0 ≤ r) (hr : r ≤ π / 2) (x : AngSphere E) :
    (sphereHomotopyEquiv hdim hr0 hr).invFun x = dirac hr0 x := rfl

/-- `S^d_r ≃ S^d` for `0 ≤ r ≤ π/2`, the small-scale homotopy type cited in Section 3 (and in
Question 8.1) of arXiv:2106.14677 from Proposition 5.3 of arXiv:1706.04876. -/
def geoSphereHomotopyEquiv (d : ℕ) (hr0 : 0 ≤ r) (hr : r ≤ π / 2) :
    MetricThickening (Rips.GeoSphere d) r ≃ₕ Examples.Sphere d :=
  ((mapIsometryEquiv (AngSphere.geoSphereIsometry d)).toHomeomorph.toHomotopyEquiv.trans
    (sphereHomotopyEquiv (by simp) hr0 hr)).trans AngSphere.homeomorph.toHomotopyEquiv

end TopComb.MetricThickening
