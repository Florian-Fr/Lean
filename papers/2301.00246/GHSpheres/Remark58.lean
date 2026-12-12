module

public import GHSpheres.Remark55
public import TopComb.OddMaps.IcosahedronCover

@[expose] public section

/-! # Remark 5.8: the icosahedron

The twelve vertices `(0, ±1, ±φ)`, `(±φ, 0, ±1)`, `(±1, ±φ, 0)` of the icosahedron, normalized,
are `±icosahedronLines i` (lib `TopComb.OddMaps`). The face spanned by the normalized
`(1, φ, 0)`, `(φ, 0, 1)`, `(φ, 0, −1)` has its centre at angle `arccos √((5 + 2√5)/15)` from its
vertices and no vertex closer (`remark_5_8_face`). Every point of `S²` is within this angle of a
vertex (lib `exists_abs_inner_icosahedronLines_ge`), which bounds `cov_{S²}(12)` and
`cov_{ℝP²}(6)` and gives the lower bound on `c_{2,k}` and `2 d_GH(S², S^k)` for `k ≥ 6`.
-/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open TopComb TopComb.Examples TopComb.OddMaps Real
open scoped RealInnerProductSpace goldenRatio

/-- The twelve vertices of the icosahedron in `S²`. -/
def icosaVertices : Finset (Rips.S 2) :=
  Finset.univ.image icosahedronLines ∪ Finset.univ.image fun i => -icosahedronLines i

theorem card_icosaVertices_le : icosaVertices.card ≤ 12 :=
  (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)

/-- The sum of the three vertices `(1, φ, 0)`, `(φ, 0, 1)`, `(φ, 0, −1)` before normalization;
it points to the centre of their face. -/
def faceSum : EuclideanSpace ℝ (Fin 3) := icosaRaw 4 + icosaRaw 2 + icosaRaw 3

private theorem inner_raw_eq (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 6) :
    ⟪z, icosaRaw i⟫ = z 0 * icosaRaw i 0 + z 1 * icosaRaw i 1 + z 2 * icosaRaw i 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  ring

private theorem faceSum_apply : faceSum 0 = 1 + 2 * φ ∧ faceSum 1 = φ ∧ faceSum 2 = 0 := by
  simp only [faceSum, icosaRaw, PiLp.add_apply]
  norm_num
  ring

private theorem faceSum_norm_sq : ‖faceSum‖ ^ 2 = (1 + 2 * φ) ^ 2 + φ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := faceSum_apply
  simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
  ring

/-- `c₀ ‖n‖ √(1 + φ²) = 3φ + 2` for the face sum `n` and `c₀ = √((5 + 2√5)/15)`. -/
private theorem cos_mul_norm : icosaCoverCos * (‖faceSum‖ * √(1 + φ ^ 2)) = 3 * φ + 2 := by
  have hφ := Real.goldenRatio_sq
  have hp := Real.goldenRatio_pos
  rw [← sq_eq_sq₀ (mul_nonneg icosaCoverCos_pos.le (by positivity)) (by positivity), mul_pow,
    mul_pow, icosaCoverCos_sq, faceSum_norm_sq, Real.sq_sqrt (by positivity)]
  linear_combination (19 / 5 + 107 / 15 * φ + 17 / 5 * φ ^ 2 + 4 / 3 * φ ^ 3) * hφ

private theorem faceSum_norm_pos : 0 < ‖faceSum‖ := by
  have hp := Real.goldenRatio_pos
  have h := faceSum_norm_sq
  by_contra hc
  rw [le_antisymm (not_lt.mp hc) (norm_nonneg _)] at h
  nlinarith

/-- The centre of the face spanned by the normalized `(1, φ, 0)`, `(φ, 0, 1)`, `(φ, 0, −1)`. -/
def faceCentre : Rips.S 2 :=
  ⟨‖faceSum‖⁻¹ • faceSum, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ faceSum_norm_pos.ne']⟩

private theorem faceCentre_inner (i : Fin 6) :
    icosaCoverCos * ⟪faceSum, icosaRaw i⟫ =
      (3 * φ + 2) * ⟪faceCentre.val, (icosahedronLines i).val⟫ := by
  have hd : 0 < √(1 + φ ^ 2) := by positivity
  have hn := faceSum_norm_pos.ne'
  rw [← cos_mul_norm]
  simp only [faceCentre, icosahedronLines, real_inner_smul_left, real_inner_smul_right]
  field_simp

private theorem faceSum_inner_raw (i : Fin 6) :
    ⟪faceSum, icosaRaw i⟫ = ![φ, -φ, 3 * φ + 2, 3 * φ + 2, 3 * φ + 2, -φ] i := by
  have hφ := Real.goldenRatio_sq
  obtain ⟨h0, h1, h2⟩ := faceSum_apply
  rw [inner_raw_eq, h0, h1, h2]
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  fin_cases i <;> simp [icosaRaw] <;> linarith [h5]

/-- Remark 5.8: the normalized vertices `(1, φ, 0)`, `(φ, 0, 1)`, `(φ, 0, −1)` span a face of the
icosahedron: their centre makes the angle `arccos √((5 + 2√5)/15)` with each of them, and no
vertex is closer to it. -/
theorem remark_5_8_face :
    (∀ i ∈ ({2, 3, 4} : Finset (Fin 6)),
      Rips.θ faceCentre (icosahedronLines i) = arccos icosaCoverCos) ∧
    ∀ v ∈ icosaVertices, arccos icosaCoverCos ≤ Rips.θ faceCentre v := by
  have hp := Real.goldenRatio_pos
  have hc := icosaCoverCos_pos
  have key (i : Fin 6) : |⟪faceCentre.val, (icosahedronLines i).val⟫| ≤ icosaCoverCos := by
    have e := faceCentre_inner i
    have hb : |⟪faceSum, icosaRaw i⟫| ≤ 3 * φ + 2 := by
      rw [faceSum_inner_raw]
      fin_cases i <;> simp [abs_of_pos hp] <;> (try rw [abs_of_pos (by positivity)]) <;> linarith
    have h3 : 0 < 3 * φ + 2 := by positivity
    rw [← mul_le_mul_iff_of_pos_left h3, ← abs_of_pos h3, ← abs_mul, ← e, abs_mul,
      abs_of_pos hc, abs_of_pos h3, mul_comm]
    exact mul_le_mul_of_nonneg_right hb hc.le
  refine ⟨fun i hi => ?_, fun v hv => ?_⟩
  · rw [Rips.angle_formula]
    congr 1
    have e := faceCentre_inner i
    rw [faceSum_inner_raw] at e
    fin_cases hi <;> simp at e ⊢ <;> nlinarith
  · rw [Rips.angle_formula]
    apply Real.arccos_le_arccos
    simp only [icosaVertices, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hv
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (le_abs_self _).trans (key i)
    · change ⟪faceCentre.val, -(icosahedronLines i).val⟫ ≤ _
      rw [inner_neg_right]
      exact (neg_le_abs _).trans (key i)

/-- Remark 5.8: `cov_{S²}(12) ≤ arccos √((5 + 2√5)/15)`. -/
theorem covS_two_twelve_le : covS 2 12 ≤ arccos icosaCoverCos := by
  refine covS_le_of_cover (arccos_nonneg _) icosaVertices card_icosaVertices_le fun x => ?_
  obtain ⟨i, hi⟩ := exists_abs_inner_icosahedronLines_ge x
  rcases le_total 0 ⟪x.val, (icosahedronLines i).val⟫ with h | h
  · refine ⟨icosahedronLines i, Finset.mem_union_left _ (by simp), ?_⟩
    rw [Rips.angle_formula]
    exact arccos_le_arccos (by rwa [abs_of_nonneg h] at hi)
  · refine ⟨-icosahedronLines i, Finset.mem_union_right _ (by simp), ?_⟩
    rw [Rips.angle_formula]
    apply arccos_le_arccos
    change _ ≤ ⟪x.val, -(icosahedronLines i).val⟫
    rw [inner_neg_right]
    rwa [abs_of_nonpos h] at hi

/-- Remark 5.8: the six icosahedral lines give `cov_{ℝP²}(6) ≤ arccos √((5 + 2√5)/15)`. -/
theorem covRP_two_six_le : covRP 2 6 ≤ arccos icosaCoverCos := by
  classical
  refine covRP_le_of_cover (arccos_nonneg _)
    (Finset.univ.image fun i => projection 2 (icosahedronLines i))
    (Finset.card_image_le.trans (by simp)) fun x => ?_
  obtain ⟨i, hi⟩ := exists_sep_icosahedronLines_le (Rips.rep x)
  refine ⟨projection 2 (icosahedronLines i), by simp, ?_⟩
  rw [← Rips.rep_proj x, Rips.pdist_proj]
  exact hi

/-- Remark 5.8: for `k ≥ 6`, `2 d_GH(S², S^k) ≥ c_{2,k} ≥ c_{2,6} ≥ π − 2 cov_{ℝP²}(6) ≥
π − 2 arccos √((5 + 2√5)/15)`. -/
theorem remark_5_8 {k : ℕ} (hk : 6 ≤ k) :
    π - 2 * arccos icosaCoverCos ≤ π - 2 * covRP 2 6 ∧ π - 2 * covRP 2 6 ≤ cnk 2 6 ∧
      cnk 2 6 ≤ cnk 2 k ∧ cnk 2 k ≤ 2 * GromovHausdorff.ghDist (GeoSphere 2) (GeoSphere k) :=
  ⟨by linarith [covRP_two_six_le], pi_sub_two_covRP_le_cnk (by norm_num) (by norm_num),
    cnk_mono_degree 2 hk, cnk_le_two_ghDist 2 k⟩

end GHSpheres
