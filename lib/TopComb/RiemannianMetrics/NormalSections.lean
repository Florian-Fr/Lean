module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import TopComb.LengthSpaces.Midpoints

/-!
# Normal sections of an embedded surface

Let `r` be a parametrization of a surface, or a hypersurface of any dimension, in a Euclidean space
`V`, and let `n` be a unit normal at the point `r p`. The plane that contains the normal at `r p`
and a point `r q` of the surface close to `r p` intersects the surface near `r p` in a smooth curve,
the normal section. The length of the part of this curve between `r p` and `r q` is at most
`(1 + ε) ‖r q - r p‖` if `q` is sufficiently close to `p`.

## Main results

* `exists_normalSection`: existence, uniqueness, smoothness and length of the normal sections.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Exercise 5.1.8.
-/

public section

open Filter Metric Set
open scoped ContDiff Topology

namespace TopComb.RiemannianMetrics

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem eventually_norm_fderiv_le [NormedSpace ℝ V] {f : E → V} {x : E} {k : ℕ∞ω}
    (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f x) {C : ℝ} (hC : ‖fderiv ℝ f x‖ < C) :
    ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖ ≤ C :=
  ((hf.fderiv_right (m := 0) (by simpa using hk)).continuousAt.norm.eventually
    (gt_mem_nhds hC)).mono fun _ hy ↦ hy.le

/-- **Normal sections.** Let `r` be a smooth map of an open set `Ω` into a Euclidean space `V` with
`dim V = dim E + 1`, such that the derivative at `p` is injective, and let `n` be a unit vector
orthogonal to its image. There is a neighbourhood `W` of `p` and, for all `q` close to `p`, a smooth
curve `c q` in `W` from `p` to `q` such that `r (c q t)` is the only point of `r W` of the form
`r p + t (r q - r p) + b n`. For every `ε > 0` the length of `r ∘ c q` is at most
`(1 + ε) ‖r q - r p‖` if `q` is sufficiently close to `p`. -/
theorem exists_normalSection (hdim : Module.finrank ℝ V = Module.finrank ℝ E + 1) {r : E → V}
    {Ω : Set E} (hΩ : IsOpen Ω) {k : ℕ∞ω} (hk : 1 ≤ k) (hr : ContDiffOn ℝ k r Ω) {p : E}
    (hp : p ∈ Ω) (hinj : Function.Injective (fderiv ℝ r p)) {n : V} (hn : ‖n‖ = 1)
    (hnr : ∀ u, inner ℝ n (fderiv ℝ r p u) = 0) :
    ∃ W ∈ 𝓝 p, W ⊆ Ω ∧ InjOn r W ∧ ∃ c : E → ℝ → E,
      (∀ᶠ q in 𝓝 p, c q 0 = p ∧ c q 1 = q ∧ ContDiffOn ℝ k (c q) (Icc 0 1) ∧
        MapsTo (c q) (Icc 0 1) W ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ W,
          (∃ b : ℝ, r z = r p + t • (r q - r p) + b • n) ↔ z = c q t) ∧
      ∀ ε > 0, ∀ᶠ q in 𝓝 p,
        eVariationOn (r ∘ c q) (Icc 0 1) ≤ ENNReal.ofReal ((1 + ε) * ‖r q - r p‖) := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hn0 : n ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hrp : ContDiffAt ℝ k r p := hr.contDiffAt (hΩ.mem_nhds hp)
  -- the projection to the tangent plane
  let T : Submodule ℝ V := (ℝ ∙ n)ᗮ
  let P : V →L[ℝ] T := T.orthogonalProjectionOnto
  have hT (v : V) : v ∈ T ↔ inner ℝ n v = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right
  have hPT (v : V) (hv : v ∈ T) : (P v : V) = v := Submodule.starProjection_eq_self_iff.2 hv
  have hP (v : V) : (∃ b : ℝ, v = b • n) ↔ P v = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal,
      Submodule.mem_span_singleton]
    exact exists_congr fun _ ↦ eq_comm
  let g : E → T := fun z ↦ P (r z)
  have hg {z : E} (hz : ContDiffAt ℝ k r z) : ContDiffAt ℝ k g z :=
    P.contDiff.contDiffAt.comp z hz
  have hg' {z : E} (hz : ContDiffAt ℝ k r z) : fderiv ℝ g z = P ∘L fderiv ℝ r z :=
    (P.hasFDerivAt.comp z (hz.differentiableAt hk0).hasFDerivAt).fderiv
  have hgp (u : E) : ((fderiv ℝ g p u : T) : V) = fderiv ℝ r p u := by
    rw [hg' hrp]
    exact hPT _ ((hT _).2 (hnr u))
  have hginj : Function.Injective (fderiv ℝ g p) := fun u v huv ↦ hinj <| by
    rw [← hgp, ← hgp, huv]
  have hfin : Module.finrank ℝ E = Module.finrank ℝ T := by
    have : Fact (Module.finrank ℝ V = Module.finrank ℝ E + 1) := ⟨hdim⟩
    exact (Submodule.finrank_orthogonal_span_singleton hn0).symm
  let A : E ≃L[ℝ] T := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ g p).toLinearMap hginj
    hfin).toContinuousLinearEquiv
  have hA : (A : E →L[ℝ] T) = fderiv ℝ g p := by ext u; rfl
  have hstrict : HasStrictFDerivAt g (A : E →L[ℝ] T) p := by
    rw [hA]
    exact (hg hrp).hasStrictFDerivAt ((hg hrp).differentiableAt hk0).hasFDerivAt hk0
  let e := hstrict.toOpenPartialHomeomorph g
  have hpe : p ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hye : g p ∈ e.target := hstrict.image_mem_toOpenPartialHomeomorph_target
  have hsp : e.symm (g p) = p := e.left_inv hpe
  have hright {y : T} (hy : y ∈ e.target) : g (e.symm y) = y := e.right_inv hy
  -- the inverse of the projection is smooth near the projection of `r p`
  have hsymm {y : T} (hy : y ∈ e.target) (h1 : e.symm y ∈ Ω)
      (h2 : fderiv ℝ g (e.symm y) ∈ range ((↑) : (E ≃L[ℝ] T) → E →L[ℝ] T)) :
      ContDiffAt ℝ k e.symm y := by
    obtain ⟨B, hB⟩ := h2
    have h3 := hg (hr.contDiffAt (hΩ.mem_nhds h1))
    exact e.contDiffAt_symm hy (f₀' := B) (hB ▸ (h3.differentiableAt hk0).hasFDerivAt) h3
  have hcs : ContinuousAt e.symm (g p) := e.continuousAt_symm hye
  have hev1 : ∀ᶠ y in 𝓝 (g p), y ∈ e.target ∧ e.symm y ∈ Ω ∧
      fderiv ℝ g (e.symm y) ∈ range ((↑) : (E ≃L[ℝ] T) → E →L[ℝ] T) := by
    have h1 : ContinuousAt (fderiv ℝ g) p :=
      ((hg hrp).fderiv_right (m := 0) (by simpa using hk)).continuousAt
    have h2 : ∀ᶠ z in 𝓝 p, z ∈ Ω ∧ fderiv ℝ g z ∈ range ((↑) : (E ≃L[ℝ] T) → E →L[ℝ] T) :=
      (hΩ.eventually_mem hp).and (h1 (hA ▸ A.nhds))
    exact (e.open_target.eventually_mem hye).and (hcs.eventually (hsp.symm ▸ h2))
  -- the surface as a graph over the tangent plane; its derivative at `r p` is the inclusion
  let ρ : T → V := fun y ↦ r (e.symm y)
  have hρ {y : T} (hy : y ∈ e.target ∧ e.symm y ∈ Ω ∧
      fderiv ℝ g (e.symm y) ∈ range ((↑) : (E ≃L[ℝ] T) → E →L[ℝ] T)) : ContDiffAt ℝ k ρ y :=
    (hr.contDiffAt (hΩ.mem_nhds hy.2.1)).comp y (hsymm hy.1 hy.2.1 hy.2.2)
  have hρ0 := hρ hev1.self_of_nhds
  have hρ' : fderiv ℝ ρ (g p) = T.subtypeL := by
    have h1 : HasFDerivAt (ρ ∘ g) (fderiv ℝ ρ (g p) ∘L fderiv ℝ g p) p :=
      (hρ0.differentiableAt hk0).hasFDerivAt.comp p ((hg hrp).differentiableAt hk0).hasFDerivAt
    have h2 : ρ ∘ g =ᶠ[𝓝 p] r := by
      filter_upwards [e.open_source.mem_nhds hpe] with z hz using congrArg r (e.left_inv hz)
    have h3 := h1.unique ((hrp.differentiableAt hk0).hasFDerivAt.congr_of_eventuallyEq h2)
    ext w
    obtain ⟨u, rfl⟩ := A.surjective w
    have h4 := congr($h3 u)
    exact h4.trans (hgp u).symm
  have hW : Ω ∩ e.source ∈ 𝓝 p := inter_mem (hΩ.mem_nhds hp) (e.open_source.mem_nhds hpe)
  refine ⟨Ω ∩ e.source, hW, inter_subset_left, fun z hz w hw hzw ↦
    e.injOn hz.2 hw.2 (congrArg P hzw), fun q t ↦ e.symm (g p + t • (g q - g p)), ?_,
    fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev1
    filter_upwards [hW, (hg hrp).continuousAt (ball_mem_nhds _ hδ)] with q hq hqδ
    set h := g q - g p with hh
    have hhδ : ‖h‖ < δ := by rw [hh, ← dist_eq_norm]; exact hqδ
    have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g p + t • h ∈ ball (g p) δ := by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hhδ
    refine ⟨by simp [hsp], ?_, fun t ht ↦ ?_, fun t ht ↦
      ⟨(hball _ (hmem ht)).2.1, e.map_target (hball _ (hmem ht)).1⟩, fun t ht z hz ↦ ?_⟩
    · simp only [hh, one_smul, add_sub_cancel]
      exact e.left_inv hq.2
    · obtain ⟨h1, h2, h3⟩ := hball _ (hmem ht)
      exact ((hsymm h1 h2 h3).comp t (contDiffAt_const.add
        (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
    · have h1 : (∃ b : ℝ, r z = r p + t • (r q - r p) + b • n) ↔ g z = g p + t • h := by
        rw [hh]
        change _ ↔ P (r z) = P (r p) + t • (P (r q) - P (r p))
        rw [← map_sub, ← map_smul, ← map_add, ← sub_eq_zero, ← map_sub, ← hP]
        exact exists_congr fun b ↦ by rw [sub_eq_iff_eq_add']
      rw [h1]
      constructor
      · intro h2
        exact (e.left_inv hz.2).symm.trans (congrArg e.symm h2)
      · rintro rfl
        exact hright (hball _ (hmem ht)).1
  · have hev2 : ∀ᶠ y in 𝓝 (g p), ‖fderiv ℝ ρ y‖ ≤ 1 + ε := by
      refine eventually_norm_fderiv_le hk hρ0 ?_
      rw [hρ']
      linarith [T.norm_subtypeL_le]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev1.and hev2)
    filter_upwards [(hg hrp).continuousAt (ball_mem_nhds _ hδ)] with q hqδ
    set h := g q - g p with hh
    have hhδ : ‖h‖ < δ := by rw [hh, ← dist_eq_norm]; exact hqδ
    have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g p + t • h ∈ ball (g p) δ := by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hhδ
    have hhr : ‖h‖ ≤ ‖r q - r p‖ := by
      have : h = P (r q - r p) := (map_sub P _ _).symm
      rw [this]
      exact T.norm_orthogonalProjectionOnto_apply_le _
    refine (TopComb.LengthSpaces.eVariationOn_le_ofReal (C := (1 + ε) * ‖h‖) (by positivity)
      fun s hs t ht ↦ ?_).trans (ENNReal.ofReal_le_ofReal (by gcongr))
    have h1 := (convex_ball (g p) δ).norm_image_sub_le_of_norm_fderiv_le (f := ρ) (C := 1 + ε)
      (fun y hy ↦ (hρ (hball y hy).1).differentiableAt hk0) (fun y hy ↦ (hball y hy).2)
      (hmem ht) (hmem hs)
    rw [dist_eq_norm]
    refine h1.trans_eq ?_
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    ring

end TopComb.RiemannianMetrics
