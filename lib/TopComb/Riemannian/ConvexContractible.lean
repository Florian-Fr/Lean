module

public import TopComb.Riemannian.Convexity
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Geodesically convex sets in a complete Riemannian manifold are contractible

Let `M` be a complete Riemannian manifold, whose distance is the Riemannian distance. Then the
exponential map `exp_p` is defined on all of `T_p M` (Hopf–Rinow, in TauCeti), and for every
`x ∈ M` there is a tangent vector `v` with `exp_p v = x` and `‖v‖ = dist p x`; the radial geodesic
`t ↦ exp_p (t • v)` on `[0, 1]` is then a metric segment from `p` to `x`
(`TopComb.isMetricSegment_riemannianExp_smul`). Two such vectors giving the same segment agree,
since `exp_p` is injective near `0` (`TopComb.eq_of_forall_riemannianExp_smul_eq`).

If `A` is geodesically convex and `p ∈ A`, the vector `v_x` is therefore unique for `x ∈ A`, and
`x ↦ v_x` is continuous on bounded `A`: its graph is closed, with values in a compact ball of
`T_p M`. The map `(t, x) ↦ exp_p (t • v_x)` stays in `A` and contracts it to `p`
(`TopComb.GeodesicallyConvex.contractibleSpace`). This is the step "a nonempty geodesically convex
set is contractible" of the proof of Corollary 2.4 of arXiv:2309.16648 (H. Adams, F. Frick,
S. Majhi, N. McBride). With the intersection lemma of `TopComb.Riemannian.Convexity`, balls of a
radius `0 < s < ρ(M)` form good covers (`TopComb.contractibleSpace_biInter_ball`).

## Main results

* `TopComb.isMetricSegment_riemannianExp_smul`: a minimizing radial geodesic is a metric segment.
* `TopComb.exists_isMetricSegment`: any two points of a complete Riemannian manifold are joined by
  a metric segment.
* `TopComb.IsMetricSegment.contMDiffAt`: metric segments are smooth at interior parameters.
* `TopComb.GeodesicallyConvex.contractibleSpace`: a nonempty bounded geodesically convex set is
  contractible.
* `TopComb.contractibleSpace_biInter_ball`: nonempty finite intersections of balls of radius
  `0 < s < ρ(M)` are contractible.
-/

@[expose] public section

open Bundle Manifold Metric Set TauCeti.Manifold
open scoped ContDiff Manifold Topology ENNReal

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-! ### Metric segments and minimizing geodesics -/

/-- **Minimizing radial geodesics are metric segments.** If `dist p (exp_p v) = ‖v‖`, then
`t ↦ exp_p (t • v)` on `[0, 1]` is a metric segment from `p` to `exp_p v`. -/
theorem isMetricSegment_riemannianExp_smul {p : M} {v : TangentSpace I p}
    (hv : dist p (riemannianExp I M p v) = ‖v‖) :
    IsMetricSegment (fun t : unitInterval ↦ riemannianExp I M p ((t : ℝ) • v)) p
      (riemannianExp I M p v) := by
  refine ⟨by simp, by simp, fun s t ↦ ?_⟩
  rw [dist_riemannianExp_smul_riemannianExp_smul hv.ge s.2 t.2, hv]

/-- On a complete Riemannian manifold, any two points are joined by a metric segment, a
minimizing radial geodesic. -/
theorem exists_isMetricSegment [CompleteSpace M] (p q : M) :
    ∃ v : TangentSpace I p, riemannianExp I M p v = q ∧ ‖v‖ = dist p q ∧
      IsMetricSegment (fun t : unitInterval ↦ riemannianExp I M p ((t : ℝ) • v)) p q := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨v, hvq, hv⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_completeSpace (I := I) p) q
  refine ⟨v, hvq, hv, ?_⟩
  have h := isMetricSegment_riemannianExp_smul (I := I) (p := p) (v := v) (by rw [hvq, hv])
  rwa [hvq] at h

omit [IsRiemannianManifold I M] in
/-- **Metric segments are smooth** at their interior parameters (TauCeti's
`TauCeti.IsGeodesicSegment.contMDiffAt`). -/
theorem IsMetricSegment.contMDiffAt [IsRiemannianManifold I M] {γ : unitInterval → M} {p q : M}
    (hγ : IsMetricSegment γ p q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (IccExtend zero_le_one γ) t :=
  (isMetricSegment_iff_isGeodesicSegment.mp hγ).contMDiffAt (I := I) ht

omit [IsRiemannianManifold I M] in
/-- **Radial geodesics with the same trace have the same velocity.** If
`exp_p (t • v) = exp_p (t • w)` for all `t ∈ [0, 1]`, then `v = w`: the exponential map is
injective on a ball around `0`. -/
theorem eq_of_forall_riemannianExp_smul_eq [T2Space M] {p : M} {v w : TangentSpace I p}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, riemannianExp I M p (t • v) = riemannianExp I M p (t • w)) :
    v = w := by
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := I) p
  have hlim (u : TangentSpace I p) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • u ∈ ball (0 : TangentSpace I p) r :=
    ((((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : TangentSpace I p)
      (by simp)).mono_left nhdsWithin_le_nhds)).eventually (ball_mem_nhds 0 hr)
  obtain ⟨t, ⟨ht0, ht1⟩, hv, hw⟩ :=
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
      ((hlim v).and (hlim w))).exists
  have := hU.injOn hv hw (h t ⟨ht0.le, ht1.le⟩)
  exact smul_right_injective _ ht0.ne' this

/-! ### Contractibility -/

/-- In a geodesically convex set `A` containing `p`, the minimizing vector at `p` towards a point
of `A` is unique. -/
theorem GeodesicallyConvex.eq_of_riemannianExp_eq [T2Space M] {A : Set M}
    (hA : GeodesicallyConvex A) {p x : M} (hp : p ∈ A) (hx : x ∈ A) {v w : TangentSpace I p}
    (hv : riemannianExp I M p v = x) (hv' : ‖v‖ = dist p x)
    (hw : riemannianExp I M p w = x) (hw' : ‖w‖ = dist p x) : v = w := by
  have sv := isMetricSegment_riemannianExp_smul (I := I) (p := p) (v := v) (by rw [hv, hv'])
  have sw := isMetricSegment_riemannianExp_smul (I := I) (p := p) (v := w) (by rw [hw, hw'])
  rw [hv] at sv
  rw [hw] at sw
  have heq := hA.eq hp hx sv sw
  exact eq_of_forall_riemannianExp_smul_eq fun t ht ↦ congrFun heq ⟨t, ht⟩

variable (I) in
include I in
/-- **A nonempty bounded geodesically convex subset of a complete Riemannian manifold is
contractible** (arXiv:2309.16648, proof of Corollary 2.4). The model `I` does not appear in the
statement, so it is an explicit argument. -/
theorem GeodesicallyConvex.contractibleSpace [CompleteSpace M] {A : Set M}
    (hA : GeodesicallyConvex A) (hbdd : Bornology.IsBounded A) (hne : A.Nonempty) :
    ContractibleSpace A := by
  classical
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨p, hp⟩ := hne
  have hdom := expDomain_eq_univ_of_completeSpace (I := I) (M := M) p
  have hexp : Continuous (riemannianExp I M p) := by
    rw [← continuousOn_univ, ← hdom]
    exact continuousOn_riemannianExp p
  obtain ⟨D, hD⟩ := hbdd.subset_closedBall p
  -- The minimizing vector `v x` at `p` towards `x`.
  have hex (x : A) := exists_riemannianExp_eq_and_norm_eq_dist hdom (x : M)
  let v : A → TangentSpace I p := fun x ↦ (hex x).choose
  have hv (x : A) : riemannianExp I M p (v x) = x := (hex x).choose_spec.1
  have hv' (x : A) : ‖v x‖ = dist p x := (hex x).choose_spec.2
  have hvD (x : A) : v x ∈ closedBall (0 : TangentSpace I p) D := by
    rw [mem_closedBall, dist_zero_right, hv', dist_comm]
    exact hD x.2
  -- `x ↦ v x` has a closed graph in `A × closedBall 0 D`, hence is continuous.
  let f : A → closedBall (0 : TangentSpace I p) D := fun x ↦ ⟨v x, hvD x⟩
  have : CompactSpace (closedBall (0 : TangentSpace I p) D) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 D)
  have hgraph : f.graph = {q : A × closedBall (0 : TangentSpace I p) D |
      riemannianExp I M p q.2 = q.1 ∧ ‖(q.2 : TangentSpace I p)‖ = dist p q.1} := by
    ext ⟨x, w⟩
    change f x = w ↔ riemannianExp I M p w = x ∧ ‖(w : TangentSpace I p)‖ = dist p x
    constructor
    · rintro rfl
      exact ⟨hv x, hv' x⟩
    · rintro ⟨h1, h2⟩
      exact Subtype.ext (hA.eq_of_riemannianExp_eq hp x.2 (hv x) (hv' x) h1 h2)
  have hf : Continuous f := by
    refine continuous_of_isClosed_graph ?_
    rw [hgraph]
    refine IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_)
    · exact hexp.comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_const.dist (continuous_subtype_val.comp continuous_fst)
  have hvc : Continuous v := continuous_subtype_val.comp hf
  -- The contraction `(t, x) ↦ exp_p (t • v x)`.
  have hmem (t : unitInterval) (x : A) : riemannianExp I M p ((t : ℝ) • v x) ∈ A := by
    have hs := isMetricSegment_riemannianExp_smul (I := I) (p := p) (v := v x)
      (by rw [hv, hv'])
    rw [hv] at hs
    exact hA.mem hp x.2 hs t
  let F : ContinuousMap.Homotopy (ContinuousMap.const A ⟨p, hp⟩) (ContinuousMap.id A) :=
    { toFun := fun q ↦ ⟨riemannianExp I M p ((q.1 : ℝ) • v q.2), hmem q.1 q.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (hexp.comp ?_) _
        exact (continuous_subtype_val.comp continuous_fst).smul (hvc.comp continuous_snd)
      map_zero_left := fun x ↦ by
        ext
        simp
      map_one_left := fun x ↦ by
        ext
        simp [hv x] }
  exact (contractible_iff_id_nullhomotopic A).mpr ⟨⟨p, hp⟩, ⟨F.symm⟩⟩

variable (I) in
include I in
/-- **Good ball covers** (arXiv:2309.16648, proof of Corollary 2.4). For `0 < s < ρ(M)`, every
nonempty finite intersection of open balls of radius `s` in a complete Riemannian manifold is
contractible. The model `I` does not appear in the statement, so it is an explicit argument. -/
theorem contractibleSpace_biInter_ball [CompleteSpace M] {ι : Type*} (c : ι → M) {s : ℝ}
    (hs : 0 < s) (h : ENNReal.ofReal s < convexityRadius M) (t : Finset ι) (ht : t.Nonempty)
    (hne : (⋂ i ∈ t, ball (c i) s).Nonempty) : ContractibleSpace ↥(⋂ i ∈ t, ball (c i) s) := by
  obtain ⟨i, hi⟩ := ht
  refine (geodesicallyConvex_biInter_ball c hs h ⟨i, hi⟩).contractibleSpace I ?_ hne
  exact isBounded_ball.subset (biInter_subset_of_mem hi)

end TopComb
