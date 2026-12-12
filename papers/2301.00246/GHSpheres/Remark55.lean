module

public import GHSpheres.ProjectiveCover
public import TopComb.Rips.Critical.SimplexThreshold
public import TopComb.Rips.Critical.CircleUpper
public import GHSpheres.Main

@[expose] public section

/-! # Remark 5.5: comparison with the covering bound of Lim–Mémoli–Smith

`covS n k` is the covering radius `cov_{Sⁿ}(k)` of the sphere by `k` points. Passing to the
quotient `ℝPⁿ` saves a point: `cov_{ℝPⁿ}(k) ≤ cov_{Sⁿ}(k+1)` (`covRP_le_covS_succ`). With
Theorems 5.2 and 5.3 the critical scale `c_{n,k}` dominates both terms of the lower bound
`max {r_n, π − 2 cov_{Sⁿ}(k+1)}` of Lim, Mémoli and Smith (`remark_5_5`).
-/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open TopComb TopComb.Examples Real

/-- The covering radius `cov_{Sⁿ}(k)`: the infimum of the radii `ε > 0` for which at most `k`
open balls of radius `ε` cover `Sⁿ`. -/
def covS (n k : ℕ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∃ A : Finset (Rips.S n), A.card ≤ k ∧ ∀ x, ∃ a ∈ A, Rips.θ x a < ε}

theorem covS_nonneg (n k : ℕ) : 0 ≤ covS n k := Real.sInf_nonneg fun _ h => h.1.le

/-- A set of at most `k` points within angle `r` of every point bounds `cov_{Sⁿ}(k)`. -/
theorem covS_le_of_cover {n k : ℕ} {r : ℝ} (hr : 0 ≤ r) (A : Finset (Rips.S n))
    (hA : A.card ≤ k) (h : ∀ x, ∃ a ∈ A, Rips.θ x a ≤ r) : covS n k ≤ r := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => csInf_le ⟨0, fun _ h => h.1.le⟩ ?_
  refine ⟨hr.trans_lt hε, A, hA, fun x => ?_⟩
  obtain ⟨a, ha, hx⟩ := h x
  exact ⟨a, ha, hx.trans_lt hε⟩

/-- A set of at most `k` points of `ℝPⁿ` within distance `r` of every point bounds
`cov_{ℝPⁿ}(k)`. -/
theorem covRP_le_of_cover {n k : ℕ} {r : ℝ} (hr : 0 ≤ r) (C : Finset (RP n))
    (hC : C.card ≤ k) (h : ∀ x, ∃ c ∈ C, Rips.pdist x c ≤ r) : covRP n k ≤ r := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => covRP_le_of_covering (hr.trans_lt hε) ?_
  refine (Nat.sInf_le (s := Rips.sizes n (Rips.Covers ε)) ⟨C, fun x => ?_, rfl⟩).trans hC
  obtain ⟨c, hc, hx⟩ := h x
  exact ⟨c, hc, hx.trans_lt hε⟩

private theorem sep_le_half_pi {n : ℕ} (x y : Rips.S n) : Rips.sep x y ≤ π / 2 := by
  rw [Rips.sep, Rips.neg_right]
  rcases le_total (Rips.θ x y) (π / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- Remark 5.5: it is easier to cover `ℝPⁿ` than `Sⁿ`, by one point. If `k + 1` points cover
`Sⁿ` at radius `ε ≤ π/2`, dropping any point `a₀` leaves `k` points whose classes cover `ℝPⁿ`:
a point covered only by `a₀` has its antipode covered by another point, since `2ε ≤ π`. -/
theorem covRP_le_covS_succ {n k : ℕ} (hk : 1 ≤ k) : covRP n k ≤ covS n (k + 1) := by
  classical
  obtain ⟨x₀⟩ := sphere_nonempty n
  refine le_csInf ⟨π + 1, by positivity, {x₀}, by simp, fun x => ⟨x₀, by simp,
    (InnerProductGeometry.angle_le_pi _ _).trans_lt (by linarith)⟩⟩ ?_
  rintro ε ⟨hε, A, hcard, hcov⟩
  rcases lt_or_ge (π / 2) ε with hbig | hsmall
  · -- one point covers `ℝPⁿ`, whose diameter is `π/2`
    refine covRP_le_of_cover hε.le {projection n x₀} (by simpa using hk) fun x => ?_
    refine ⟨projection n x₀, by simp, ?_⟩
    rw [← Rips.rep_proj x, Rips.pdist_proj]
    exact (sep_le_half_pi _ _).trans hbig.le
  · obtain ⟨a₀, ha₀, -⟩ := hcov x₀
    have hcard' : ((A.erase a₀).image (projection n)).card ≤ k :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem ha₀]; omega)
    refine covRP_le_of_cover hε.le _ hcard' fun x => ?_
    set y := Rips.rep x
    have hx : x = projection n y := (Rips.rep_proj x).symm
    obtain ⟨a, ha, hya⟩ := hcov y
    by_cases h : a = a₀
    · obtain ⟨b, hb, hyb⟩ := hcov (-y)
      have hb₀ : b ≠ a₀ := by
        intro e
        have t := Rips.triangle y a₀ (-y)
        rw [Rips.neg_right, Rips.self, Rips.comm a₀ (-y)] at t
        rw [h] at hya
        rw [e] at hyb
        linarith
      refine ⟨projection n b, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hb₀, hb⟩), ?_⟩
      rw [hx, Rips.pdist_proj, ← Rips.sep_neg]
      exact ((min_le_left _ _).trans hyb.le)
    · refine ⟨projection n a, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h, ha⟩), ?_⟩
      rw [hx, Rips.pdist_proj]
      exact (min_le_left _ _).trans hya.le

/-- Remark 5.5: the critical scale dominates the lower bound
`2 d_GH(Sⁿ, S^k) ≥ max {r_n, π − 2 cov_{Sⁿ}(k+1)}` of Lim, Mémoli and Smith, for `k > n ≥ 1`. -/
theorem remark_5_5 {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    max (simplexAngle n) (π - 2 * covS n (k + 1)) ≤ cnk n k := by
  refine max_le ?_ ?_
  · rw [← (cnk_simplex hn).2]
    exact cnk_mono_degree n hk
  · have h := covRP_le_covS_succ (n := n) (show 1 ≤ k by omega)
    linarith [pi_sub_two_covRP_le_cnk hn hk.le]

/-- The bound of Lim, Mémoli and Smith recovered from the Main Theorem and Remark 5.5. -/
theorem remark_5_5_ghDist {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    max (simplexAngle n) (π - 2 * covS n (k + 1)) ≤
      2 * GromovHausdorff.ghDist (GeoSphere n) (GeoSphere k) :=
  (remark_5_5 hn hk).trans (cnk_le_two_ghDist n k)

theorem simplexAngle_one : simplexAngle 1 = 2 * π / 3 := by
  rw [simplexAngle, show (-1 : ℝ) / ((1 : ℕ) + 1) = cos (2 * π / 3) by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num]
  exact arccos_cos (by positivity) (by linarith [pi_pos])

/-- Remark 5.5 for `n = 1`: `2 d_GH(S¹, S^{2ℓ}) ≥ c_{1,2ℓ} = 2πℓ/(2ℓ+1)` and
`2 d_GH(S¹, S^{2ℓ+1}) ≥ c_{1,2ℓ+1} = 2πℓ/(2ℓ+1)`. -/
theorem remark_5_5_circle (l : ℕ) (hl : 0 < l) :
    2 * π * l / (2 * (l : ℝ) + 1) ≤ 2 * GromovHausdorff.ghDist (GeoSphere 1) (GeoSphere (2 * l)) ∧
      2 * π * l / (2 * (l : ℝ) + 1) ≤
        2 * GromovHausdorff.ghDist (GeoSphere 1) (GeoSphere (2 * l + 1)) :=
  ⟨(cnk_circle l hl).2 ▸ cnk_le_two_ghDist 1 (2 * l),
    (cnk_circle l hl).1 ▸ cnk_le_two_ghDist 1 (2 * l + 1)⟩

/-- Remark 5.5: `c_{1,k} > r_1` for `k ≥ 4`. -/
theorem simplexAngle_one_lt_cnk {k : ℕ} (hk : 4 ≤ k) : simplexAngle 1 < cnk 1 k := by
  have h4 : cnk 1 (2 * 2) = 2 * π * (2 : ℕ) / (2 * ((2 : ℕ) : ℝ) + 1) := (cnk_circle 2 two_pos).2
  have hm := cnk_mono_degree 1 (show 2 * 2 ≤ k by omega)
  rw [h4] at hm
  rw [simplexAngle_one]
  push_cast at hm
  linarith [pi_pos]

end GHSpheres
