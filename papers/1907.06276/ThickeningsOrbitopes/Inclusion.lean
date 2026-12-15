module

public import TopComb.MetricThickening.Circle.Inclusion
public import ThickeningsOrbitopes.BorsukUlam
public import ThickeningsOrbitopes.Determinant
public import ThickeningsOrbitopes.Orbitope
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# The maps between `VR^m(S¹; r)` and the boundary of the orbitope (Section 5)

Section 5 of arXiv:1907.06276 compares the metric thickening `VR^m(S¹; r)` with the boundary
`∂B_{2k}` of the Barvinok–Novik orbitope `B_{2k} = conv(sm_{2k}(S¹))` through three maps.

* The extension `sm_{2k}(Σ λ_i δ_{t_i}) = Σ λ_i sm_{2k}(t_i)` of the symmetric moment curve to
  finitely supported laws (`smLaw`, and `smExt` on `VR^m(S¹; r)`); it is continuous
  (`continuous_smExt`) and, for `r < 2πk/(2k+1)`, misses the origin by Theorem 5
  (`smExt_ne_zero`).
* The radial projection `p : ℝ^{2k} ∖ {0} → ∂B_{2k}`, `p(x) = x / g(x)` for the gauge `g` of
  `B_{2k}` (`radialProj`); the orbitope is a compact convex set with the origin in its
  interior (`zero_mem_interior_orbitope`), so `p` is continuous on `ℝ^{2k} ∖ {0}` and lands in
  `∂B_{2k}`. The composite `p ∘ sm_{2k} : VR^m(S¹; r) → ∂B_{2k}` for `r < 2πk/(2k+1)` is
  `smProj`.
* The map `ι : ∂B_{2k} → VR^m(S¹; r)`, `ι(Σ λ_i sm_{2k}(t_i)) = Σ λ_i δ_{t_i}`, for
  `r ≥ 2π(k−1)/(2k−1)` (`iota`, `iotaAt`). It is defined for all `k` in one way: `iota k x` is
  a law `μ` of `VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(μ) = x`, chosen by `Classical.choice`,
  and a Dirac mass if there is none. The support of every law `μ` with `sm_{2k}(μ) = x` is mapped
  into every face of `B_{2k}` containing `x` (`symMomentGeo_mem_of_isExtreme`), in particular
  into the minimal face of `x`; when the law with `sm_{2k}(μ) = x` is unique, `iota k x` is that
  law (`iota_eq_of_unique`). That `ι` is well defined and continuous on `∂B_{2k}` rests on the
  facial structure of `B_{2k}` (Corollary 12, Lemma 20); see `CircleCase.lean` for `k = 1`.

Whenever `sm_{2k}(ι(x)) = x`, `p ∘ sm_{2k} ∘ ι` is the identity of `∂B_{2k}`
(`smProj_iotaAt`), the retraction in the proof of Corollary 21. Finally `∂B_{2k}` is
homeomorphic to `S^{2k−1}` for `k ≥ 1` (`nonempty_frontier_orbitope_homeomorph_sphere`).

The proofs are in the library module `TopComb.MetricThickening.Circle.Inclusion` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.smLaw, reducible]
alias smLaw := TopComb.CircleThickening.smLaw

@[inherit_doc TopComb.CircleThickening.smExt, reducible]
alias smExt := TopComb.CircleThickening.smExt

@[inherit_doc TopComb.CircleThickening.smLaw_apply]
alias smLaw_apply := TopComb.CircleThickening.smLaw_apply

@[inherit_doc TopComb.CircleThickening.smLaw_dirac]
alias smLaw_dirac := TopComb.CircleThickening.smLaw_dirac

@[inherit_doc TopComb.CircleThickening.smExt_dirac]
alias smExt_dirac := TopComb.CircleThickening.smExt_dirac

@[inherit_doc TopComb.CircleThickening.continuous_smLaw]
alias continuous_smLaw := TopComb.CircleThickening.continuous_smLaw

@[inherit_doc TopComb.CircleThickening.continuous_smExt]
alias continuous_smExt := TopComb.CircleThickening.continuous_smExt

@[inherit_doc TopComb.CircleThickening.smLaw_mem_convexHull]
alias smLaw_mem_convexHull := TopComb.CircleThickening.smLaw_mem_convexHull

@[inherit_doc TopComb.CircleThickening.diam_support_le]
alias diam_support_le := TopComb.CircleThickening.diam_support_le

@[inherit_doc TopComb.CircleThickening.smExt_ne_zero]
alias smExt_ne_zero := TopComb.CircleThickening.smExt_ne_zero

@[inherit_doc TopComb.CircleThickening.range_symMomentGeo]
alias range_symMomentGeo := TopComb.CircleThickening.range_symMomentGeo

@[inherit_doc TopComb.CircleThickening.symMomentGeo_mem_orbitope]
alias symMomentGeo_mem_orbitope := TopComb.CircleThickening.symMomentGeo_mem_orbitope

@[inherit_doc TopComb.CircleThickening.smLaw_mem_orbitope]
alias smLaw_mem_orbitope := TopComb.CircleThickening.smLaw_mem_orbitope

@[inherit_doc TopComb.CircleThickening.symMomentGeo_mem_of_isExtreme]
alias symMomentGeo_mem_of_isExtreme := TopComb.CircleThickening.symMomentGeo_mem_of_isExtreme

@[inherit_doc TopComb.CircleThickening.OrbitopeBody.isBounded]
alias OrbitopeBody.isBounded := TopComb.CircleThickening.OrbitopeBody.isBounded

@[inherit_doc TopComb.CircleThickening.OrbitopeBody.mem_nhds_zero]
alias OrbitopeBody.mem_nhds_zero := TopComb.CircleThickening.OrbitopeBody.mem_nhds_zero

@[inherit_doc TopComb.CircleThickening.OrbitopeBody.isVonNBounded]
alias OrbitopeBody.isVonNBounded := TopComb.CircleThickening.OrbitopeBody.isVonNBounded

@[inherit_doc TopComb.CircleThickening.OrbitopeBody.frontier_subset]
alias OrbitopeBody.frontier_subset := TopComb.CircleThickening.OrbitopeBody.frontier_subset

@[inherit_doc TopComb.CircleThickening.OrbitopeBody.zero_notMem_frontier]
alias OrbitopeBody.zero_notMem_frontier :=
  TopComb.CircleThickening.OrbitopeBody.zero_notMem_frontier

@[inherit_doc TopComb.CircleThickening.OrbitopeBody.gauge_pos]
alias OrbitopeBody.gauge_pos := TopComb.CircleThickening.OrbitopeBody.gauge_pos

@[inherit_doc TopComb.CircleThickening.OrbitopeBody.gauge_eq_one_iff]
alias OrbitopeBody.gauge_eq_one_iff := TopComb.CircleThickening.OrbitopeBody.gauge_eq_one_iff

@[inherit_doc TopComb.CircleThickening.radialProj, reducible]
alias radialProj := TopComb.CircleThickening.radialProj

@[inherit_doc TopComb.CircleThickening.gauge_radialProj]
alias gauge_radialProj := TopComb.CircleThickening.gauge_radialProj

@[inherit_doc TopComb.CircleThickening.radialProj_mem_frontier]
alias radialProj_mem_frontier := TopComb.CircleThickening.radialProj_mem_frontier

@[inherit_doc TopComb.CircleThickening.radialProj_of_mem_frontier]
alias radialProj_of_mem_frontier := TopComb.CircleThickening.radialProj_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.radialProj_eq_smul]
alias radialProj_eq_smul := TopComb.CircleThickening.radialProj_eq_smul

@[inherit_doc TopComb.CircleThickening.continuousOn_radialProj]
alias continuousOn_radialProj := TopComb.CircleThickening.continuousOn_radialProj

@[inherit_doc TopComb.CircleThickening.smProj, reducible]
alias smProj := TopComb.CircleThickening.smProj

@[inherit_doc TopComb.CircleThickening.smProj_apply]
alias smProj_apply := TopComb.CircleThickening.smProj_apply

@[inherit_doc TopComb.CircleThickening.faceScale, reducible]
alias faceScale := TopComb.CircleThickening.faceScale

@[inherit_doc TopComb.CircleThickening.faceScale_nonneg]
alias faceScale_nonneg := TopComb.CircleThickening.faceScale_nonneg

@[inherit_doc TopComb.CircleThickening.faceScale_one]
alias faceScale_one := TopComb.CircleThickening.faceScale_one

@[inherit_doc TopComb.CircleThickening.widenScale, reducible]
alias widenScale := TopComb.CircleThickening.widenScale

@[inherit_doc TopComb.CircleThickening.weights_widenScale]
alias weights_widenScale := TopComb.CircleThickening.weights_widenScale

@[inherit_doc TopComb.CircleThickening.isometry_widenScale]
alias isometry_widenScale := TopComb.CircleThickening.isometry_widenScale

@[inherit_doc TopComb.CircleThickening.smExt_widenScale]
alias smExt_widenScale := TopComb.CircleThickening.smExt_widenScale

@[inherit_doc TopComb.CircleThickening.iota, reducible]
alias iota := TopComb.CircleThickening.iota

@[inherit_doc TopComb.CircleThickening.iotaAt, reducible]
alias iotaAt := TopComb.CircleThickening.iotaAt

@[inherit_doc TopComb.CircleThickening.smExt_iota]
alias smExt_iota := TopComb.CircleThickening.smExt_iota

@[inherit_doc TopComb.CircleThickening.iota_eq_of_unique]
alias iota_eq_of_unique := TopComb.CircleThickening.iota_eq_of_unique

@[inherit_doc TopComb.CircleThickening.smProj_iotaAt]
alias smProj_iotaAt := TopComb.CircleThickening.smProj_iotaAt

@[inherit_doc TopComb.CircleThickening.nonempty_frontier_orbitope_homeomorph_sphere]
alias nonempty_frontier_orbitope_homeomorph_sphere :=
  TopComb.CircleThickening.nonempty_frontier_orbitope_homeomorph_sphere

end ThickeningsOrbitopes
