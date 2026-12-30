module

public import TopComb.MetricThickening.CriticalSphere.Basic

@[expose] public section

/-!
# Metric thickenings: Section 3 and Main Theorem (1) of arXiv:1706.04876

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/Basic.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The Dirac embedding `x ↦ δ_x` of `X` into the metric thickening `K^m`. -/
alias diracEmb := TopComb.CriticalSphere.diracEmb
/-- **Lemma 3.6** of arXiv:1706.04876: if every simplex of `K` has diameter at most `r ≥ 0`, then
`K^m` is an `r`-thickening of `X`; in particular `d_GH(X, K^m) ≤ r`. -/
alias lemma_3_6 := TopComb.CriticalSphere.lemma_3_6
/-- `VR^m_<(X; r)` is a metric `r`-thickening (the remark after Lemma 3.6 of arXiv:1706.04876). -/
alias isRThickening_vietorisRipsLt := TopComb.CriticalSphere.isRThickening_vietorisRipsLt
/-- `VR^m_≤(X; r)` is a metric `r`-thickening (the remark after Lemma 3.6 of arXiv:1706.04876). -/
alias isRThickening_vietorisRipsLe := TopComb.CriticalSphere.isRThickening_vietorisRipsLe
/-- `Č^m_<(X; r)` is a metric `2r`-thickening (the remark after Lemma 3.6 of arXiv:1706.04876). -/
alias isRThickening_cechLt := TopComb.CriticalSphere.isRThickening_cechLt
/-- `Č^m_≤(X; r)` is a metric `2r`-thickening (the remark after Lemma 3.6 of arXiv:1706.04876). -/
alias isRThickening_cechLe := TopComb.CriticalSphere.isRThickening_cechLe
/-- **Main Theorem (1)** of arXiv:1706.04876, convention `<`: for `r > 0`, `VR^m_<(X; r)` is an
`r`-thickening of `X`; in particular `d_GH(X, VR^m_<(X; r)) ≤ r`. -/
alias main_theorem_1_lt := TopComb.CriticalSphere.main_theorem_1_lt
/-- **Main Theorem (1)** of arXiv:1706.04876, convention `≤`: for `r > 0`, `VR^m_≤(X; r)` is an
`r`-thickening of `X`; in particular `d_GH(X, VR^m_≤(X; r)) ≤ r`. -/
alias main_theorem_1_le := TopComb.CriticalSphere.main_theorem_1_le
/-- The convention after Definition 3.1 of arXiv:1706.04876: `VR^m_<(X; 0)` is empty. -/
alias vietorisRipsLt_zero_isEmpty := TopComb.CriticalSphere.vietorisRipsLt_zero_isEmpty
/-- The convention after Definition 3.1 of arXiv:1706.04876: `VR^m_≤(X; 0)` is `X` as a metric
space, through the Dirac embedding. -/
@[reducible] alias vietorisRipsLeZeroIsometryEquiv :=
  TopComb.CriticalSphere.vietorisRipsLeZeroIsometryEquiv
/-- The example before Lemma 3.7 of arXiv:1706.04876: a map with `d(x, x') ≤ r ⇒
d(f(x), f(x')) ≤ r` sends simplices of `VR_≤(X; r)` to simplices of `VR_≤(Y; r)`, so it induces a
map `VR^m_≤(X; r) → VR^m_≤(Y; r)`. -/
alias image_mem_vietorisRipsLe := TopComb.CriticalSphere.image_mem_vietorisRipsLe
/-- **Lemma 3.7** of arXiv:1706.04876: if a `c`-Lipschitz map `f : X → Y` sends simplices of `K`
to simplices of `L`, then the induced map `K^m → L^m`, `Σ λᵢ xᵢ ↦ Σ λᵢ f(xᵢ)`, is
`c`-Lipschitz. -/
alias lemma_3_7 := TopComb.CriticalSphere.lemma_3_7
/-- The estimate in the proof of Lemma 3.9 of arXiv:1706.04876:
`d((1 − t)μ + tν, (1 − t')μ' + t'ν') ≤ max {d(μ, μ'), d(ν, ν')} + |t' − t| d(μ', ν')`. -/
alias lemma_3_9_dist_le := TopComb.CriticalSphere.lemma_3_9_dist_le
/-- **Lemma 3.9** of arXiv:1706.04876: if `f : K^m → K^m` is continuous and
`H(μ, t) = (1 − t)μ + t f(μ)` lies in `K^m` for all `μ` and `t`, then `H` is continuous. -/
alias lemma_3_9 := TopComb.CriticalSphere.lemma_3_9
/-- A nonempty finite set whose pairwise distances are `< r` has diameter `ρ` for some `ρ < r`. -/
alias exists_lt_forall_dist_le := TopComb.CriticalSphere.exists_lt_forall_dist_le
/-- A symmetric reflexive-at-`z` relation that holds on `s` and between `s` and `z` holds on
`s ∪ {z}`. -/
alias forall_mem_union_singleton := TopComb.CriticalSphere.forall_mem_union_singleton
/-- A retraction `g : K^m → X` of the Dirac embedding is a homotopy equivalence with homotopy
inverse the Dirac embedding, when every face together with the image under `g` of a law supported
on it is a face: the linear homotopy `(1 − t)μ + t δ_{g(μ)}` stays in `K^m` (Lemma 3.9). -/
@[reducible] alias retractionHomotopyEquiv := TopComb.CriticalSphere.retractionHomotopyEquiv

end MetricReconstruction
