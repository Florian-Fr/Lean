module

public import TopComb.CurvatureOfGluings.SurfaceLinks

/-!
# The angles of convex polygons

* `cornerAngle S p`: the **angle** of a convex set `S` at the point `p`, the largest angle at `p`
  between two points of `S`.
* `exists_isometryEquiv_directions`: at a corner `p` of a convex polygon `S` the set of directions
  is isometric to a segment whose length is the angle of `S` at `p`, and this angle is less than
  `π`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.2 and 4.2.3.
-/

@[expose] public section

open Real Set Filter Topology TauCeti TopComb.PolyhedralSpaces TopComb.Discontinuity
open InnerProductGeometry EuclideanGeometry
open scoped NNReal

namespace TopComb.CurvatureOfGluings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {p : E}

/-- The **angle** of a convex set `S` at the point `p`: the largest angle at `p` between two points
of `S`. It is `0` if `S` contains no other point than `p`. -/
noncomputable def cornerAngle (S : Set E) (p : E) : ℝ :=
  sSup {θ | ∃ q ∈ S, ∃ q' ∈ S, q ≠ p ∧ q' ≠ p ∧ ∠ q p q' = θ}

/-- The angle is the diameter of the set of directions. -/
theorem cornerAngle_eq_sSup_dist (hS : Convex ℝ S) (hp : p ∈ S) :
    cornerAngle S p = sSup {θ | ∃ v ∈ (ConeCharts.euclidean E).directions S p,
      ∃ w ∈ (ConeCharts.euclidean E).directions S p, dist v w = θ} := by
  refine congrArg sSup (Set.ext fun θ => ⟨?_, ?_⟩)
  · rintro ⟨q, hq, q', hq', hne, hne', rfl⟩
    refine ⟨_, normalize_mem_directions hS hp hq (sub_ne_zero.2 hne), _,
      normalize_mem_directions hS hp hq' (sub_ne_zero.2 hne'), ?_⟩
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h2 := norm_pos_iff.2 (sub_ne_zero.2 hne')
    change InnerProductGeometry.angle (‖q - p‖⁻¹ • (q - p)) (‖q' - p‖⁻¹ • (q' - p)) = _
    rw [angle_smul_left_of_pos _ _ (inv_pos.2 h1), angle_smul_right_of_pos _ _ (inv_pos.2 h2)]
    rfl
  · rintro ⟨v, hv, w, hw, rfl⟩
    have key {v : AngSphere E} (hv : v ∈ (ConeCharts.euclidean E).directions S p) :
        ∃ r : ℝ, 0 < r ∧ p + r • (v : E) ∈ S := by
      have hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), (ConeCharts.euclidean E).exp p r v ∈ S := hv
      obtain ⟨r, h1, h2⟩ := (hv.and self_mem_nhdsWithin).exists
      have h2 : 0 < r := h2
      rw [ConeCharts.exp_euclidean p h2.le] at h1
      exact ⟨r, h2, h1⟩
    obtain ⟨r, hr, h1⟩ := key hv
    obtain ⟨s, hs, h2⟩ := key hw
    refine ⟨_, h1, _, h2, ?_, ?_, ?_⟩
    · simpa using ⟨hr.ne', v.coe_ne_zero⟩
    · simpa using ⟨hs.ne', w.coe_ne_zero⟩
    · rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left,
        add_sub_cancel_left, angle_smul_left_of_pos _ _ hr, angle_smul_right_of_pos _ _ hs]
      rfl

/-- Two directions at an extreme point of a convex set are not opposite. -/
theorem dist_lt_pi_of_mem_extremePoints (hp : p ∈ extremePoints ℝ S) {v w : AngSphere E}
    (hv : v ∈ (ConeCharts.euclidean E).directions S p)
    (hw : w ∈ (ConeCharts.euclidean E).directions S p) : dist v w < π := by
  refine lt_of_le_of_ne (AngSphere.dist_le_pi _ _) fun h => ?_
  have hneg : w = -v := by
    rw [← dist_eq_zero, dist_comm, AngSphere.dist_neg_left, h, sub_self]
  subst hneg
  have hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), (ConeCharts.euclidean E).exp p r v ∈ S := hv
  have hw : ∀ᶠ r in 𝓝[>] (0 : ℝ), (ConeCharts.euclidean E).exp p r (-v) ∈ S := hw
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((hv.and hw).and self_mem_nhdsWithin).exists
  have h3 : 0 < r := h3
  rw [ConeCharts.exp_euclidean p h3.le] at h1 h2
  have h4 := hp.2 h1 h2 ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by
    rw [AngSphere.coe_neg]
    module⟩
  rw [add_eq_left, smul_eq_zero] at h4
  exact h4.elim h3.ne' v.coe_ne_zero

/-- Let `u = a v + b w` with `a < 0 ≤ b`. If the angle of `u` and `w` is at most the angle `θ` of
`v` and `w`, and `u ≠ -v`, then `u = w`. -/
private theorem eq_of_neg {v w u : AngSphere E} {a b : ℝ} (ha : a < 0) (hb : 0 ≤ b)
    (h : a • (v : E) + b • (w : E) = u) (hu : dist v u < π) (hle : dist v u ≤ dist v w) :
    u = w := by
  rcases hb.eq_or_lt with rfl | hb
  · exfalso
    rw [zero_smul, add_zero] at h
    have h1 := congrArg norm h
    rw [norm_smul, v.coe_norm, u.coe_norm, mul_one, Real.norm_eq_abs, abs_of_neg ha] at h1
    have h2 : u = -v := AngSphere.ext (by
      rw [← h, AngSphere.coe_neg, show a = -1 by linarith, neg_one_smul])
    rw [h2, AngSphere.dist_self_neg] at hu
    exact lt_irrefl _ hu
  · have h1 : (w : E) ∈ Submodule.span ℝ≥0 {(v : E), (u : E)} := by
      refine Submodule.mem_span_pair.2 ⟨(-a / b).toNNReal, b⁻¹.toNNReal, ?_⟩
      rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ (by
        have := neg_pos.2 ha; positivity), Real.coe_toNNReal _ (by positivity), ← h, smul_add,
        smul_smul, smul_smul, inv_mul_cancel₀ hb.ne', one_smul, ← add_assoc, ← add_smul]
      have : -a / b + b⁻¹ * a = 0 := by ring
      rw [this, zero_smul, zero_add]
    have h2 : dist v u = dist v w + dist w u :=
      angle_eq_angle_add_add_angle_add_of_mem_span w.coe_ne_zero h1
    exact (dist_eq_zero.1 (le_antisymm (by linarith) dist_nonneg)).symm

/-- Two directions in the plane that are neither equal nor opposite span the plane. -/
theorem span_pair_eq_top [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ 2) {v w : AngSphere E}
    (hvw : v ≠ w) (hd : dist v w < π) :
    Module.finrank ℝ E = 2 ∧ Submodule.span ℝ {(v : E), (w : E)} = ⊤ := by
  have hli : LinearIndependent ℝ ![(v : E), (w : E)] := by
    by_contra hcon
    rw [LinearIndependent.pair_iff' v.coe_ne_zero] at hcon
    push Not at hcon
    obtain ⟨a, ha⟩ := hcon
    have h1 := congrArg norm ha
    rw [norm_smul, v.coe_norm, w.coe_norm, mul_one, Real.norm_eq_abs] at h1
    rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
    · exact hvw (AngSphere.ext (by rw [← ha, one_smul]))
    · have h2 : w = -v := AngSphere.ext (by rw [← ha, AngSphere.coe_neg, neg_one_smul])
      rw [h2, AngSphere.dist_self_neg] at hd
      exact lt_irrefl _ hd
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; lia)
  rw [Matrix.range_cons_cons_empty] at h2
  exact ⟨by lia, h2⟩

section Arcs

variable [FiniteDimensional ℝ E] {T : Set (AngSphere E)}

/-- A nonempty convex polyhedral set in the unit circle without opposite points contains two points
such that all points of the set lie between them. -/
theorem exists_forall_between (hdim : Module.finrank ℝ E ≤ 2) (hT : IsPolyhedralSet T)
    (hlt : ∀ v ∈ T, ∀ w ∈ T, dist v w < π) (hne : T.Nonempty) :
    ∃ v ∈ T, ∃ w ∈ T, ∀ u ∈ T, dist v u + dist u w = dist v w := by
  have hc : IsCompact T := hT.isClosed.isCompact
  obtain ⟨z, ⟨hv, hw⟩, hmax⟩ := (hc.prod hc).exists_isMaxOn (hne.prod hne)
    (continuous_dist (α := AngSphere E)).continuousOn
  obtain ⟨v, w⟩ := z
  have hmax {u u' : AngSphere E} (hu : u ∈ T) (hu' : u' ∈ T) : dist u u' ≤ dist v w :=
    isMaxOn_iff.1 hmax (u, u') ⟨hu, hu'⟩
  refine ⟨v, hv, w, hw, fun u hu => ?_⟩
  by_cases hvw : v = w
  · subst hvw
    have h1 := hmax hv hu
    have h2 := hmax hu hv
    rw [dist_self] at h1 h2
    linarith [dist_nonneg (x := v) (y := u), dist_nonneg (x := u) (y := v), dist_self v]
  obtain ⟨-, hspan⟩ := span_pair_eq_top hdim hvw (hlt v hv w hw)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hspan ▸ Submodule.mem_top (x := (u : E)))
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · refine (angle_eq_angle_add_add_angle_add_of_mem_span u.coe_ne_zero ?_).symm
    exact Submodule.mem_span_pair.2 ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  · obtain rfl := eq_of_neg hb ha ((add_comm _ _).trans hab) (hlt w hw u hu)
      ((hmax hw hu).trans (dist_comm v w).le)
    rw [dist_self, zero_add]
  · obtain rfl := eq_of_neg ha hb hab (hlt v hv u hu) (hmax hv hu)
    rw [dist_self, add_zero]
  · exfalso
    have h1 : dist v w = dist v (-u) + dist (-u) w := by
      refine angle_eq_angle_add_add_angle_add_of_mem_span (-u).coe_ne_zero ?_
      refine Submodule.mem_span_pair.2 ⟨(-a).toNNReal, (-b).toNNReal, ?_⟩
      rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ (neg_nonneg.2 ha.le),
        Real.coe_toNNReal _ (neg_nonneg.2 hb.le), AngSphere.coe_neg, ← hab]
      module
    have h2 := (ConeCharts.sphere E).mem_of_between hT hv hw
      (by rw [sqrt_one, one_mul]; exact hlt v hv w hw) h1.symm
    have h3 := hlt u hu _ h2
    rw [AngSphere.dist_self_neg] at h3
    exact lt_irrefl _ h3

/-- A nonempty convex polyhedral set in the unit circle without opposite points is isometric to a
segment, whose length `θ` is the largest distance of two points of the set. -/
theorem exists_isometryEquiv_Icc (hdim : Module.finrank ℝ E ≤ 2) (hT : IsPolyhedralSet T)
    (hlt : ∀ v ∈ T, ∀ w ∈ T, dist v w < π) (hne : T.Nonempty) :
    ∃ θ, 0 ≤ θ ∧ θ < π ∧ IsGreatest {θ | ∃ v ∈ T, ∃ w ∈ T, dist v w = θ} θ ∧
      Nonempty (Icc 0 θ ≃ᵢ T) := by
  obtain ⟨v, hv, w, hw, hbet⟩ := exists_forall_between hdim hT hlt hne
  have hπ' : √1 * dist v w < π := by rw [sqrt_one, one_mul]; exact hlt v hv w hw
  have hd {u u' : AngSphere E} (hu : u ∈ T) (hu' : u' ∈ T) :
      dist u u' = |dist v u - dist v u'| := by
    rcases le_total (dist v u) (dist v u') with h | h
    · rw [(ConeCharts.sphere E).dist_eq_sub_of_between hπ' (hbet u hu) (hbet u' hu') h,
        abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 h)]
    · rw [dist_comm, (ConeCharts.sphere E).dist_eq_sub_of_between hπ' (hbet u' hu') (hbet u hu) h,
        abs_of_nonneg (sub_nonneg.2 h)]
  have hmem {u : AngSphere E} (hu : u ∈ T) : dist v u ∈ Icc 0 (dist v w) :=
    ⟨dist_nonneg, by linarith [hbet u hu, dist_nonneg (x := u) (y := w)]⟩
  refine ⟨dist v w, dist_nonneg, hlt v hv w hw, ⟨⟨v, hv, w, hw, rfl⟩, ?_⟩,
    ⟨(IsometryEquiv.mk (Equiv.ofBijective (fun u : T => (⟨dist v u, hmem u.2⟩ : Icc 0 (dist v w)))
      ⟨fun u u' h => ?_, fun s => ?_⟩) ?_).symm⟩⟩
  · rintro _ ⟨u, hu, u', hu', rfl⟩
    rw [hd hu hu', abs_le]
    constructor <;> linarith [(hmem hu).1, (hmem hu).2, (hmem hu').1, (hmem hu').2]
  · refine Subtype.ext (dist_eq_zero.1 ?_)
    have h : dist v (u : AngSphere E) = dist v (u' : AngSphere E) := congrArg Subtype.val h
    rw [hd u.2 u'.2, h, sub_self, abs_zero]
  · obtain ⟨m, h1, h2⟩ := (ConeCharts.sphere E).exists_between hπ' s.2
    exact ⟨⟨m, (ConeCharts.sphere E).mem_of_between hT hv hw hπ' (by rw [h1, h2]; ring)⟩,
      Subtype.ext h1⟩
  · exact Isometry.of_dist_eq fun u u' => (hd u.2 u'.2).symm

end Arcs

/-- **The directions at a corner**: at a corner `p` of a convex polygon `S` the set of directions is
isometric to a segment whose length is the angle of `S` at `p`, and this angle is less than `π`. -/
theorem exists_isometryEquiv_directions [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ 2)
    (hS : IsPolyhedralSet S) (hconv : Convex ℝ S) (hp : p ∈ extremePoints ℝ S)
    (hne : ((ConeCharts.euclidean E).directions S p).Nonempty) :
    cornerAngle S p < π ∧ Nonempty (Icc 0 (cornerAngle S p) ≃ᵢ
      ((ConeCharts.euclidean E).directions S p : Set (AngSphere E))) := by
  obtain ⟨θ, -, hπ, hg, e⟩ := exists_isometryEquiv_Icc hdim
    ((ConeCharts.euclidean E).isPolyhedralSet_directions hS hp.1)
    (fun v hv w hw => dist_lt_pi_of_mem_extremePoints hp hv hw) hne
  have h1 : cornerAngle S p = θ := (cornerAngle_eq_sSup_dist hconv hp.1).trans hg.csSup_eq
  exact h1 ▸ ⟨hπ, e⟩

/-- If there is no direction at `p`, then the angle is `0`. -/
theorem cornerAngle_eq_zero_of_directions_eq_empty (hS : Convex ℝ S) (hp : p ∈ S)
    (h : (ConeCharts.euclidean E).directions S p = ∅) : cornerAngle S p = 0 := by
  rw [cornerAngle_eq_sSup_dist hS hp, h]
  simp

/-- The angle of a convex set is not negative. -/
theorem cornerAngle_nonneg (S : Set E) (p : E) : 0 ≤ cornerAngle S p := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨q, -, q', -, -, -, rfl⟩
  exact EuclideanGeometry.angle_nonneg _ _ _

end TopComb.CurvatureOfGluings
