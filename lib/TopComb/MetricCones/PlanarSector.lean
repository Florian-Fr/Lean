module

public import TopComb.MetricCones.ShortestPaths
public import TopComb.MetricGluing.IntrinsicSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Planar sectors with their intrinsic metrics

`KCone.exists_planarSector_equiv`: for `0 ≤ α < 2π` **the Euclidean cone over a segment of length
`α` is the planar sector of angle `α` with its intrinsic metric** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 3.6.19). For `α > π` the sector is not convex, and its
intrinsic metric is not the metric of the plane.

The map `KCone.planarMap` to the plane does not increase distances, and it preserves the distances
of points whose angles differ by at most `π`. So it is an isometry near each point of the cone, and
the general theorem on intrinsic distances `MetricGluing.intrinsicEDist_eq_gluingEDist` applies.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricGluing
open scoped ENNReal NNReal Topology

noncomputable section

namespace TopComb.MetricCones

/-- The **planar sector** of the points `ρ e^{iφ}` with `0 ≤ ρ` and `0 ≤ φ ≤ α`. -/
def planarSector (α : ℝ) : Set ℂ :=
  {z | ∃ ρ φ : ℝ, 0 ≤ ρ ∧ φ ∈ Icc 0 α ∧ z = ρ * Complex.exp (φ * Complex.I)}

/-- The law of cosines for `r e^{iφ}` and `s e^{iψ}`. -/
theorem norm_polar_sub_sq (r s φ ψ : ℝ) :
    ‖(r * Complex.exp (φ * Complex.I) - s * Complex.exp (ψ * Complex.I) : ℂ)‖ ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * cos |φ - ψ| := by
  rw [cos_abs, cos_sub, Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im]
  linear_combination r ^ 2 * sin_sq_add_cos_sq φ + s ^ 2 * sin_sq_add_cos_sq ψ

theorem angDist_Icc_eq_min {a b : ℝ} (x y : Icc a b) : angDist x y = min |(x : ℝ) - y| π :=
  angDist_eq_min x y

namespace KCone

variable {α : ℝ} [Nonempty (Icc 0 α)]

private theorem sqrt_zero_mul_le {t : ℝ} : √0 * t ≤ π := by simp [pi_pos.le]

/-- The map `(r, φ) ↦ r e^{iφ}` from the cone over `[0, α]` to the plane. -/
def planarMap (p : KCone 0 (Icc 0 α)) : ℂ :=
  radius p * Complex.exp ((p.exists_eq_mk.choose : ℝ) * Complex.I)

theorem planarMap_mk {r : ℝ} (hr : 0 ≤ r) (φ : Icc 0 α) :
    planarMap (mk 0 r φ) = r * Complex.exp ((φ : ℝ) * Complex.I) := by
  have h1 := (mk 0 r φ).exists_eq_mk.choose_spec
  rw [planarMap]
  generalize (mk 0 r φ).exists_eq_mk.choose = ψ at h1 ⊢
  rw [radius_mk hr sqrt_zero_mul_le] at h1 ⊢
  rcases ((mk_eq_mk_iff hr sqrt_zero_mul_le hr sqrt_zero_mul_le).1 h1).2 with h2 | h2 | h2
  · simp [h2]
  · simp [pi_pos.ne] at h2
  · rw [edist_eq_zero.1 h2]

theorem norm_planarMap (p : KCone 0 (Icc 0 α)) : ‖planarMap p‖ = radius p := by
  rw [planarMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (radius_nonneg p)]

/-- The planar distance is the distance in the cone for points whose angles differ by at most
`π`. -/
theorem dist_planarMap_of_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {φ ψ : Icc 0 α}
    (h : |(φ : ℝ) - ψ| ≤ π) :
    dist (planarMap (mk 0 r φ)) (planarMap (mk 0 s ψ)) = dist (mk 0 r φ) (mk 0 s ψ) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_mk_mk_sq hr hs, planarMap_mk hr, planarMap_mk hs,
    dist_eq_norm, norm_polar_sub_sq, angDist_Icc_eq_min, min_eq_left h]

theorem lipschitzWith_planarMap : LipschitzWith 1 (planarMap (α := α)) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul]
  obtain ⟨φ, hφ⟩ := p.exists_eq_mk
  obtain ⟨ψ, hψ⟩ := q.exists_eq_mk
  have hp := radius_nonneg p
  have hq := radius_nonneg q
  rw [hφ, hψ]
  rcases le_total |(φ : ℝ) - ψ| π with h | h
  · exact (dist_planarMap_of_le hp hq h).le
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_mk_mk_sq hp hq, planarMap_mk hp, planarMap_mk hq,
      dist_eq_norm, norm_polar_sub_sq, angDist_Icc_eq_min, min_eq_right h, cos_pi]
    nlinarith [neg_one_le_cos |(φ : ℝ) - ψ|, mul_nonneg hp hq]

theorem injective_planarMap (hα : α < 2 * π) : Function.Injective (planarMap (α := α)) := by
  intro p q h
  have h1 : radius p = radius q := by rw [← norm_planarMap, h, norm_planarMap]
  obtain ⟨φ, hφ⟩ := p.exists_eq_mk
  obtain ⟨ψ, hψ⟩ := q.exists_eq_mk
  rw [hφ, hψ, ← h1, planarMap_mk (radius_nonneg p), planarMap_mk (radius_nonneg p)] at h
  rw [hφ, hψ, ← h1, mk_eq_mk_iff (radius_nonneg p) sqrt_zero_mul_le (radius_nonneg p)
    sqrt_zero_mul_le]
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne (radius p) 0 with h2 | h2
  · exact .inl h2
  refine .inr (.inr ?_)
  have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h2) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have h4 : (φ : ℝ) = ψ + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h5 : n = 0 := by
    have h6 : (n : ℝ) < 1 := by nlinarith [φ.2.2, ψ.2.1, pi_pos]
    have h7 : (-1 : ℝ) < n := by nlinarith [φ.2.1, ψ.2.2, pi_pos]
    have h8 : n < 1 := by exact_mod_cast h6
    have h9 : -1 < n := by exact_mod_cast h7
    omega
  rw [h5, Int.cast_zero, zero_mul, add_zero] at h4
  rw [Subtype.ext h4, edist_self]

theorem isClosedEmbedding_planarMap (hα : α < 2 * π) :
    Topology.IsClosedEmbedding (planarMap (α := α)) := by
  have h : IsProperMap (planarMap (α := α)) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨lipschitzWith_planarMap.continuous, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (isCompact_closedBall apex R).of_isClosed_subset
      (hK.isClosed.preimage lipschitzWith_planarMap.continuous) fun p hp => ?_
    rw [Metric.mem_closedBall, dist_apex_right, ← norm_planarMap]
    exact hR _ hp
  exact .of_continuous_injective_isClosedMap h.continuous (injective_planarMap hα) h.isClosedMap

theorem planarMap_mem (p : KCone 0 (Icc 0 α)) : planarMap p ∈ planarSector α :=
  ⟨radius p, _, radius_nonneg p, p.exists_eq_mk.choose.2, rfl⟩

/-- Near each point of the sector the map from the cone is an isometry. -/
theorem eventually_exists_planarMap_eq (hα : α < 2 * π) (p : KCone 0 (Icc 0 α)) :
    ∀ᶠ z in 𝓝 (⟨planarMap p, planarMap_mem p⟩ : planarSector α), ∃ q : KCone 0 (Icc 0 α),
      (⟨planarMap q, planarMap_mem q⟩ : planarSector α) = z ∧
        edist p q = edist (planarMap p) z := by
  have hs (z : planarSector α) : ∃ q : KCone 0 (Icc 0 α), planarMap q = z := by
    obtain ⟨-, ρ, φ, hρ, hφ, rfl⟩ := z
    exact ⟨mk 0 ρ ⟨φ, hφ⟩, planarMap_mk hρ _⟩
  choose g hg using hs
  have hgc : Continuous g := by
    rw [(isClosedEmbedding_planarMap hα).isInducing.continuous_iff]
    simpa only [Function.comp_def, hg] using continuous_subtype_val
  have hgp : g ⟨planarMap p, planarMap_mem p⟩ = p := injective_planarMap hα (hg _)
  obtain ⟨φ, hφ⟩ := p.exists_eq_mk
  rcases (radius_nonneg p).eq_or_lt with h0 | h0
  · -- the apex
    refine .of_forall fun z => ⟨g z, Subtype.ext (hg z), ?_⟩
    have h1 : planarMap p = 0 := by rw [← norm_eq_zero, norm_planarMap, ← h0]
    rw [radius_eq_zero_iff.1 h0.symm, edist_dist, edist_dist, dist_apex_left, ← norm_planarMap, hg,
      ← radius_eq_zero_iff.1 h0.symm, h1, dist_zero_left]
  · -- the other points: the angles are continuous
    have h1 : Tendsto (fun z => (g z).exists_eq_mk.choose)
        (𝓝 (⟨planarMap p, planarMap_mem p⟩ : planarSector α)) (𝓝 φ) := by
      refine tendsto_base (κ := 0) (r := fun z => radius (g z)) h0 (by simp [pi_pos]) ?_ ?_
      · have := (continuous_radius.comp hgc).tendsto ⟨planarMap p, planarMap_mem p⟩
        rwa [Function.comp_apply, hgp] at this
      · have := hgc.tendsto ⟨planarMap p, planarMap_mem p⟩
        rw [hgp] at this
        rw [← hφ]
        exact this.congr fun z => (g z).exists_eq_mk.choose_spec
    filter_upwards [h1 (Metric.ball_mem_nhds φ pi_pos)] with z hz
    refine ⟨g z, Subtype.ext (hg z), ?_⟩
    have h2 := (g z).exists_eq_mk.choose_spec
    replace hz : dist (g z).exists_eq_mk.choose φ < π := hz
    rw [← hg z, edist_dist, edist_dist]
    generalize (g z).exists_eq_mk.choose = ψ at hz h2
    have h3 : |(φ : ℝ) - ψ| ≤ π := by
      rw [abs_sub_comm, ← Real.dist_eq]; exact hz.le
    rw [hφ, h2, dist_planarMap_of_le (radius_nonneg p) (radius_nonneg _) h3]

/-- **The intrinsic distance of a planar sector** of angle less than `2π` is the distance of the
Euclidean cone over the interval `[0, α]`. -/
theorem intrinsicEDist_planarMap (hα : α < 2 * π) (p q : KCone 0 (Icc 0 α)) :
    intrinsicEDist (⟨planarMap p, planarMap_mem p⟩ : planarSector α)
      ⟨planarMap q, planarMap_mem q⟩ = edist p q := by
  have hα' : 0 ≤ α := (Classical.arbitrary (Icc 0 α)).2.1.trans (Classical.arbitrary (Icc 0 α)).2.2
  have := isGeodesicSpace_interval 0 hα'
  let f : KCone 0 (Icc 0 α) → planarSector α := fun p => ⟨planarMap p, planarMap_mem p⟩
  have h1 := intrinsicEDist_eq_gluingEDist (f := f) (fun p q => lipschitzWith_planarMap p q)
    (fun z => by
      obtain ⟨-, ρ, φ, hρ, hφ, rfl⟩ := z
      exact ⟨mk 0 ρ ⟨φ, hφ⟩, Subtype.ext (planarMap_mk hρ _)⟩)
    (fun p C hC => by
      filter_upwards [eventually_exists_planarMap_eq hα p] with z ⟨q, hq, hq'⟩
      refine ⟨q, hq, hq'.le.trans ?_⟩
      exact le_mul_of_one_le_left zero_le (ENNReal.one_le_coe_iff.2 hC.le)) p q
  refine h1.trans ((gluingEDist_le_edist _ p q).antisymm ?_)
  refine edist_le_gluingEDist (f := id) LipschitzWith.id (fun a b hab => ?_) p q
  exact edist_eq_zero.2 (injective_planarMap hα (congrArg Subtype.val hab))

omit [Nonempty (Icc 0 α)] in
/-- **The cone over a segment is a planar sector** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 3.6.19): the Euclidean cone over the interval `[0, α]`,
`0 ≤ α < 2π`, is isometric to the planar sector of angle `α` with its intrinsic metric. -/
theorem exists_planarSector_equiv (h0 : 0 ≤ α) (hα : α < 2 * π) :
    ∃ e : KCone 0 (Icc 0 α) ≃ᵢ IntrinsicSpace (planarSector α), ∀ (r : ℝ) (φ : Icc 0 α), 0 ≤ r →
      (((toIntrinsicSpace.symm (e (mk 0 r φ)) : planarSector α)) : ℂ) =
        r * Complex.exp ((φ : ℝ) * Complex.I) := by
  have : Nonempty (Icc 0 α) := ⟨⟨0, le_rfl, h0⟩⟩
  let f : KCone 0 (Icc 0 α) → IntrinsicSpace (planarSector α) := fun p =>
    toIntrinsicSpace ⟨planarMap p, planarMap_mem p⟩
  have hf : Isometry f := fun p q => by
    rw [edist_toIntrinsicSpace, intrinsicEDist_planarMap hα]
  have hs : Function.Surjective f := fun z => by
    obtain ⟨⟨-, ρ, φ, hρ, hφ, rfl⟩, rfl⟩ := toIntrinsicSpace.surjective z
    exact ⟨mk 0 ρ ⟨φ, hφ⟩, congrArg toIntrinsicSpace (Subtype.ext (planarMap_mk hρ _))⟩
  exact ⟨⟨.ofBijective f ⟨hf.injective, hs⟩, hf⟩, fun r φ hr => planarMap_mk hr φ⟩

end KCone

end TopComb.MetricCones
