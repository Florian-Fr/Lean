module

public import TopComb.Nerve.CechHomotopy
public import TopComb.Riemannian.ConvexContractible

/-!
# Corollary 2.4: Čech complexes of a Riemannian manifold below the convexity radius

Corollary 2.4 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride) in its homotopy
form. Let `M` be a complete Riemannian manifold and `ρ(M)` its convexity radius
(`TopComb.convexityRadius`). For `0 < r < ρ(M)` the open balls of radius `r` are geodesically
convex, so their nonempty finite intersections are geodesically convex and hence contractible
(`TopComb.contractibleSpace_biInter_ball`): they form a good cover of `M`, whose nerve is the Čech
complex `Č(M; r)`. The nerve lemma (Lemma 2.3) then gives `Č(M; r) ≃ M`, and its functorial form
shows that the inclusion `Č(M; r) ↪ Č(M; r')` is a homotopy equivalence for `0 < r ≤ r' < ρ(M)`.
-/

@[expose] public section

open AbstractSimplicialComplex Bundle Manifold
open scoped ContDiff Manifold ENNReal ContinuousMap

namespace HausdorffGH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

variable (I) in
include I in
/-- Below the convexity radius, the open balls of radius `r > 0` of a complete Riemannian manifold
form a good cover. -/
theorem isGoodBallCover_of_lt_convexityRadius {r : ℝ} (hr : 0 < r)
    (hρ : ENNReal.ofReal r < TopComb.convexityRadius M) : TopComb.Nerve.IsGoodBallCover M r :=
  fun σ hσ hne ↦ TopComb.contractibleSpace_biInter_ball I id hr hρ σ hσ hne

variable (I) in
include I in
/-- **Corollary 2.4 of arXiv:2309.16648, first part.** Let `M` be a complete Riemannian manifold.
For `0 < r < ρ(M)`, the Čech complex `Č(M; r)` is homotopy equivalent to `M`. -/
theorem corollary_2_4_homotopyEquiv {r : ℝ} (hr : 0 < r)
    (hρ : ENNReal.ofReal r < TopComb.convexityRadius M) :
    Nonempty (M ≃ₕ (cechComplex (Set.univ : Set M) r hr).Realization) :=
  TopComb.Nerve.nonempty_homotopyEquiv_cechComplex hr
    (isGoodBallCover_of_lt_convexityRadius I hr hρ)

variable (I) in
include I in
/-- **Corollary 2.4 of arXiv:2309.16648, second part.** Let `M` be a complete Riemannian manifold.
For `0 < r ≤ r' < ρ(M)`, the inclusion `Č(M; r) ↪ Č(M; r')` is a homotopy equivalence. -/
theorem corollary_2_4_realizationMap {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hrr' : r ≤ r')
    (hρ : ENNReal.ofReal r' < TopComb.convexityRadius M) :
    ∃ e : (cechComplex (Set.univ : Set M) r hr).Realization ≃ₕ
        (cechComplex (Set.univ : Set M) r' hr').Realization,
      ⇑e = realizationMap (cechComplex_mono _ hr hr' hrr') :=
  TopComb.Nerve.exists_homotopyEquiv_realizationMap_cechComplex hr hr' hrr'
    (isGoodBallCover_of_lt_convexityRadius I hr
      ((ENNReal.ofReal_le_ofReal hrr').trans_lt hρ))
    (isGoodBallCover_of_lt_convexityRadius I hr' hρ)

end HausdorffGH
