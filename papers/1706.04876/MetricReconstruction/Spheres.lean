module

public import TopComb.MetricThickening.CriticalSphere.Spheres
public import MetricReconstruction.Basic

@[expose] public section

/-!
# Vietoris–Rips thickenings of spheres at small scales: Proposition 5.3 of arXiv:1706.04876

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/Spheres.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The vector `Σ λᵢ xᵢ ∈ E` of a law `Σ λᵢ δ_{xᵢ}` on the unit sphere of `E` (the map `f` of
Section 5 of arXiv:1706.04876). On a law of a metric thickening it is the library's spherical
barycenter `TopComb.MetricThickening.barycenter`. -/
@[reducible] alias sphereMean := TopComb.CriticalSphere.sphereMean
alias inner_sphereMean := TopComb.CriticalSphere.inner_sphereMean
alias norm_sphereMean_le := TopComb.CriticalSphere.norm_sphereMean_le
/-- If the support of a law on the sphere has angular diameter at most `ρ ≤ π/2` and its mean is
nonzero, the radial projection of the mean is within angle `ρ` of every support point
(`TopComb.MetricThickening.dist_normalize_barycenter_le`). -/
alias dist_normalize_sphereMean_le := TopComb.CriticalSphere.dist_normalize_sphereMean_le
/-- `π/2` lies below the regular-simplex angle `arccos(−1/dim E)`. -/
alias half_pi_lt_arccos := TopComb.CriticalSphere.half_pi_lt_arccos
/-- A law of `K^m` as a law of `VR^m_≤(S; r)`, when the faces of `K` have diameter at most `r`. -/
@[reducible] alias toMetricThickening := TopComb.CriticalSphere.toMetricThickening
alias continuous_toMetricThickening := TopComb.CriticalSphere.continuous_toMetricThickening
alias sphereMean_ne_zero := TopComb.CriticalSphere.sphereMean_ne_zero
/-- The map `πf : K^m → S`, `μ ↦ f(μ)/‖f(μ)‖`. -/
@[reducible] alias sphereProjection := TopComb.CriticalSphere.sphereProjection
alias sphereProjection_apply := TopComb.CriticalSphere.sphereProjection_apply
/-- `πf` is a homotopy equivalence with homotopy inverse the Dirac embedding, when every simplex
`σ` of `K` together with the point `πf(μ)` of a law `μ` supported on `σ` is a simplex. -/
@[reducible] alias sphereHomotopyEquiv := TopComb.CriticalSphere.sphereHomotopyEquiv
/-- A finite set together with a point within distance `ρ` of all its points has diameter at most
`ρ` when the set does. -/
alias dist_le_of_mem_union_singleton := TopComb.CriticalSphere.dist_le_of_mem_union_singleton
/-- **Proposition 5.3** of arXiv:1706.04876 for `0 < r ≤ π/2`, convention `≤`: the map
`πf : VR^m_≤(S; r) → S` is a homotopy equivalence, with homotopy inverse the Dirac embedding. -/
alias proposition_5_3_le := TopComb.CriticalSphere.proposition_5_3_le
/-- **Proposition 5.3** of arXiv:1706.04876 for `0 < r ≤ π/2`, convention `<`: the map
`πf : VR^m_<(S; r) → S` is a homotopy equivalence, with homotopy inverse the Dirac embedding. -/
alias proposition_5_3_lt := TopComb.CriticalSphere.proposition_5_3_lt
/-- The chordal distance is `2 sin(θ/2)` for the angle `θ`, and `θ/2` lies in `[−π/2, π/2]`. -/
alias half_angle_mem_Icc := TopComb.CriticalSphere.half_angle_mem_Icc
alias chord_eq := TopComb.CriticalSphere.chord_eq
alias arcsin_half_mem_Icc := TopComb.CriticalSphere.arcsin_half_mem_Icc
/-- For `0 ≤ c ≤ 2`, a chordal distance is at most `c` exactly when the angle is at most
`2 arcsin(c/2)`. -/
alias chord_le_iff := TopComb.CriticalSphere.chord_le_iff
/-- For `0 ≤ c ≤ 2`, a chordal distance is less than `c` exactly when the angle is less than
`2 arcsin(c/2)`. -/
alias chord_lt_iff := TopComb.CriticalSphere.chord_lt_iff
/-- For `0 < c ≤ √2`, the geodesic scale `2 arcsin(c/2)` lies in `(0, π/2]`. -/
alias arcsin_scale_mem := TopComb.CriticalSphere.arcsin_scale_mem
/-- The identity of the sphere induces a homeomorphism between the thickenings of a complex `K`
for the chordal metric and a complex `L` for the geodesic metric with the same faces. -/
@[reducible] alias chordAngleHomeomorph := TopComb.CriticalSphere.chordAngleHomeomorph
/-- The homotopy equivalence of a chordal thickening with the sphere obtained from a geodesic one
through `chordAngleHomeomorph`, and the description of its two maps. -/
alias exists_chord_homotopyEquiv := TopComb.CriticalSphere.exists_chord_homotopyEquiv
/-- **Proposition 5.3** of arXiv:1706.04876 for the chordal metric and `0 < c ≤ √2`, convention
`≤`: the map `πf : VR^m_≤(S; c) → S` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. -/
alias proposition_5_3_chordal_le := TopComb.CriticalSphere.proposition_5_3_chordal_le
/-- **Proposition 5.3** of arXiv:1706.04876 for the chordal metric and `0 < c ≤ √2`, convention
`<`: the map `πf : VR^m_<(S; c) → S` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. -/
alias proposition_5_3_chordal_lt := TopComb.CriticalSphere.proposition_5_3_chordal_lt

end MetricReconstruction
