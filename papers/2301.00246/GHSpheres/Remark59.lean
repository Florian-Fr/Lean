module

public import GHSpheres.Remark55
public import TopComb.OddMaps.Hexacosichoron

@[expose] public section

/-! # Remark 5.9: the 600-cell

The vertices of the 600-cell are in lib `TopComb.OddMaps.Hexacosichoron`. Distinct vertices
are at angle at least `π/5` and Euclidean distance at least `φ⁻¹`; the four vertices
`e₀ = (1, 0, 0, 0)`, `(φ/2, ½, φ⁻¹/2, 0)`, `(φ/2, ½, −φ⁻¹/2, 0)`, `(φ/2, φ⁻¹/2, 0, ½)` span a
tetrahedral cell, whose centre is at angle `arccos ((3 + √5)/(4√2))` from its vertices with no
vertex closer. This angle is the covering radius of the vertex set, which gives the bounds on
`cov_{S³}(120)`, `cov_{ℝP³}(60)`, `c_{3,60}` and `2 d_GH(S³, S⁶⁰)`.

The paper gives the angle as `arccos ((1 + √5)/(2√3))`, the angle between the centre of a
triangular face of the 600-cell and its vertices. The centre of a cell is farther from the
vertices (`remark_5_9_cell_centre`), so the formalization uses `arccos ((3 + √5)/(4√2))`; see
the README.
-/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open TopComb TopComb.Examples TopComb.OddMaps TopComb.OddMaps.Hexacosichoron Real
open scoped RealInnerProductSpace goldenRatio

/-- Remark 5.9: the 120 vertices `±eᵢ`, `(±½, ±½, ±½, ±½)` and the even permutations of
`(±φ/2, ±½, ±φ⁻¹/2, 0)` are distinct unit vectors, closed under `v ↦ −v`. -/
theorem remark_5_9_vertices :
    vertices.length = 120 ∧ vertices.Nodup ∧ (∀ v ∈ vertices, ‖v.toR‖ = 1) ∧
      ∀ v ∈ vertices, v.neg ∈ vertices :=
  ⟨vertices_length, vertices_nodup, fun _ hv => norm_toR hv, neg_mem⟩

/-- Remark 5.9: the closest vertices are at Euclidean distance `φ⁻¹` and angle `π/5`. -/
theorem remark_5_9_closest :
    (∀ v ∈ vertices, ∀ w ∈ vertices, v ≠ w →
      φ⁻¹ ≤ dist v.toR w.toR ∧ π / 5 ≤ InnerProductGeometry.angle v.toR w.toR) ∧
    dist e0.toR a1.toR = φ⁻¹ ∧ InnerProductGeometry.angle e0.toR a1.toR = π / 5 := by
  have hi := inner_cell e0 (by simp) a1 (by simp) (by decide)
  refine ⟨fun v hv w hw h => ⟨inv_goldenRatio_le_dist hv hw h, pi_div_five_le_angle hv hw h⟩,
    ?_, ?_⟩
  · have g : φ⁻¹ ^ 2 = 2 - φ := by
      rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq, ← Real.one_sub_goldenConj]; ring
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), @norm_sub_sq_real,
      norm_toR e0_mem, norm_toR a1_mem, hi, g]
    ring
  · rw [InnerProductGeometry.angle, norm_toR e0_mem, norm_toR a1_mem, hi, mul_one, div_one,
      arccos_half_goldenRatio]

private theorem angle_cellSum {v : Vec} (hv : v ∈ vertices) :
    InnerProductGeometry.angle cellSum.raw v.toR =
      arccos (⟪cellSum.raw, v.toR⟫ / ‖cellSum.raw‖) := by
  rw [InnerProductGeometry.angle, norm_toR hv, mul_one]

private theorem norm_cellSum_pos : 0 < ‖cellSum.raw‖ := by
  have h := cellCentre_inner_eq e0 (by simp)
  have he : ⟪cellSum.raw, e0.toR⟫ ≠ 0 := by
    rw [Vec.toR, real_inner_smul_right, Vec.inner_raw]
    have : cellSum.dot e0 = ⟨28, 12⟩ := by decide
    rw [this]
    simp only [Coord.val]
    positivity
  rcases (norm_nonneg cellSum.raw).lt_or_eq with h' | h'
  · exact h'
  · rw [← h', mul_zero] at h; exact absurd h he

/-- Remark 5.9: the four listed vertices span a cell of the 600-cell. They are pairwise at angle
`π/5`, their centre (the direction of `cellSum`) is at angle `arccos ((3 + √5)/(4√2))` from each
of them, and no vertex is closer to it. -/
theorem remark_5_9_cell :
    (∀ v ∈ [e0, a1, a2, a3], ∀ w ∈ [e0, a1, a2, a3], v ≠ w →
      InnerProductGeometry.angle v.toR w.toR = π / 5) ∧
    (∀ v ∈ [e0, a1, a2, a3], InnerProductGeometry.angle cellSum.raw v.toR = arccos coverCos) ∧
    ∀ v ∈ vertices, arccos coverCos ≤ InnerProductGeometry.angle cellSum.raw v.toR := by
  have mem : ∀ v ∈ [e0, a1, a2, a3], v ∈ vertices := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl)
    exacts [e0_mem, a1_mem, a2_mem, a3_mem]
  have hn := norm_cellSum_pos
  refine ⟨fun v hv w hw h => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [InnerProductGeometry.angle, norm_toR (mem v hv), norm_toR (mem w hw),
      inner_cell v hv w hw h, mul_one, div_one, arccos_half_goldenRatio]
  · rw [angle_cellSum (mem v hv), cellCentre_inner_eq v hv, mul_div_assoc, div_self hn.ne',
      mul_one]
  · rw [angle_cellSum hv]
    apply arccos_le_arccos
    rw [div_le_iff₀ hn]
    exact cellCentre_inner_le hv

/-- Remark 5.9 (with the angle of a cell): `cov_{S³}(120) ≤ arccos ((3 + √5)/(4√2))`. -/
theorem covS_three_le : covS 3 120 ≤ arccos coverCos := by
  refine covS_le_of_cover (arccos_nonneg _) points card_points_le fun x => ?_
  obtain ⟨v, hv, h⟩ := exists_angle_le x
  exact ⟨point v hv, mem_points hv, h⟩

/-- Remark 5.9 (with the angle of a cell): the 60 lines through the vertices give
`cov_{ℝP³}(60) ≤ arccos ((3 + √5)/(4√2))`. -/
theorem covRP_three_le : covRP 3 60 ≤ arccos coverCos := by
  classical
  let f : {v // v ∈ lineReps} → RP 3 := fun v => projection 3 (point v.1 (lineReps_sub _ v.2))
  have hmem : ∀ v (hv : v ∈ lineReps), f ⟨v, hv⟩ ∈ (lineReps.attach.map f).toFinset :=
    fun v hv => List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨v, hv⟩, List.mem_attach _ _, rfl⟩)
  refine covRP_le_of_cover (arccos_nonneg _) (lineReps.attach.map f).toFinset
    ((List.toFinset_card_le _).trans (by rw [List.length_map, List.length_attach,
      lineReps_length])) fun x => ?_
  obtain ⟨v, hv, h⟩ := exists_angle_le (Rips.rep x)
  have hx : x = projection 3 (Rips.rep x) := (Rips.rep_proj x).symm
  rcases lineReps_cover v hv with hr | hr
  · refine ⟨f ⟨v, hr⟩, hmem v hr, ?_⟩
    rw [hx, Rips.pdist_proj]
    exact (min_le_left _ _).trans h
  · refine ⟨f ⟨v.neg, hr⟩, hmem _ hr, ?_⟩
    have e : point v.neg (lineReps_sub _ hr) = -point v hv :=
      Subtype.ext (Vec.toR_neg v)
    rw [hx, Rips.pdist_proj, e, Rips.sep_flip]
    exact (min_le_left _ _).trans h

/-- Remark 5.9 (with the angle of a cell): `2 d_GH(S³, S⁶⁰) ≥ c_{3,60} ≥ π − 2 cov_{ℝP³}(60) ≥
π − 2 arccos ((3 + √5)/(4√2))`. -/
theorem remark_5_9 :
    π - 2 * arccos coverCos ≤ π - 2 * covRP 3 60 ∧ π - 2 * covRP 3 60 ≤ cnk 3 60 ∧
      cnk 3 60 ≤ 2 * GromovHausdorff.ghDist (GeoSphere 3) (GeoSphere 60) :=
  ⟨by linarith [covRP_three_le], pi_sub_two_covRP_le_cnk (by norm_num) (by norm_num),
    cnk_le_two_ghDist 3 60⟩

/-- The angle `arccos ((1 + √5)/(2√3))` printed in Remark 5.9 is smaller than the angle
`arccos ((3 + √5)/(4√2))` between the centre of a cell and its vertices, and no vertex of the
600-cell lies within the printed angle of the centre of a cell. -/
theorem remark_5_9_cell_centre :
    arccos ((1 + √5) / (2 * √3)) < arccos coverCos ∧
      ∃ x : Rips.S 3, ∀ v (hv : v ∈ vertices),
        arccos ((1 + √5) / (2 * √3)) < Rips.θ x (point v hv) := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have s5 : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have p3 : 0 < √3 := by positivity
  have hc := coverCos_pos
  have lt : coverCos < (1 + √5) / (2 * √3) := by
    rw [← pow_lt_pow_iff_left₀ hc.le (by positivity) two_ne_zero, coverCos_sq, div_pow,
      mul_pow, h3, Real.goldenRatio]
    nlinarith
  have le1 : (1 + √5) / (2 * √3) ≤ 1 := by
    rw [div_le_one (by positivity), ← pow_le_pow_iff_left₀ (by positivity) (by positivity)
      two_ne_zero, mul_pow, h3]
    nlinarith
  have key : arccos ((1 + √5) / (2 * √3)) < arccos coverCos :=
    arccos_lt_arccos (by linarith) lt le1
  refine ⟨key, ⟨‖cellSum.raw‖⁻¹ • cellSum.raw, ?_⟩, fun v hv => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ norm_cellSum_pos.ne']
  · refine key.trans_le ?_
    rw [Rips.θ, InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr norm_cellSum_pos)]
    exact remark_5_9_cell.2.2 v hv

end GHSpheres
