module

public import GHSpheres.Remark55
public import GHSpheres.Adjacent
public import TopComb.GromovHausdorff.Codistortion

@[expose] public section

/-! # Table 1 and the limit of `2 d_GH(Sⁿ, S^k)`

The lower bounds of Table 1 (`table_1_lower`), its entry `2 d_GH(S¹, S²) = 2π/3`
(`table_1_one_two`), the bound `2 d_GH(Sⁿ, S^k) ≤ π` from the
Kalton–Ostrovskii formula with constant functions (`two_ghDist_le_pi`), and
`2 d_GH(Sⁿ, S^k) → π` as `k → ∞` (`tendsto_two_ghDist`), which §1 cites from Lim, Mémoli and
Smith.
-/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open TopComb Metric Filter Topology Real

/-- `2 d_GH(Sⁿ, S^k) ≤ π`, from the Kalton–Ostrovskii formula (§3) with constant functions:
all distances lie in `[0, π]`. -/
theorem two_ghDist_le_pi (n k : ℕ) :
    2 * GromovHausdorff.ghDist (GeoSphere n) (GeoSphere k) ≤ π := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (GeoSphere n))
  obtain ⟨y₀⟩ := (inferInstance : Nonempty (GeoSphere k))
  have hπ := pi_pos.le
  have d (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ π) (hb : 0 ≤ b) (hb' : b ≤ π) :
      edist a b ≤ ENNReal.ofReal π := by
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  have h := ofReal_two_mul_ghDist_eq_iInf_codistortion (GeoSphere n) (GeoSphere k)
  have le : ENNReal.ofReal (2 * GromovHausdorff.ghDist (GeoSphere n) (GeoSphere k)) ≤
      ENNReal.ofReal π := by
    rw [h]
    refine iInf₂_le_of_le (fun _ => y₀) (fun _ => x₀) (max_le (max_le ?_ ?_) ?_)
    · exact mapEDistortion_le_iff.mpr fun x x' =>
        d _ _ dist_nonneg (GeoSphere.dist_le_pi _ _) dist_nonneg (GeoSphere.dist_le_pi _ _)
    · exact mapEDistortion_le_iff.mpr fun y y' =>
        d _ _ dist_nonneg (GeoSphere.dist_le_pi _ _) dist_nonneg (GeoSphere.dist_le_pi _ _)
    · exact pairECodistortion_le_iff.mpr fun x y =>
        d _ _ dist_nonneg (GeoSphere.dist_le_pi _ _) dist_nonneg (GeoSphere.dist_le_pi _ _)
  exact (ENNReal.ofReal_le_ofReal_iff hπ).mp le

/-- §1 (Proposition 1.8 of Lim, Mémoli and Smith): `2 d_GH(Sⁿ, S^k) → π` as `k → ∞`. -/
theorem tendsto_two_ghDist (n : ℕ) :
    Tendsto (fun k => 2 * GromovHausdorff.ghDist (GeoSphere n) (GeoSphere k)) atTop (𝓝 π) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_cnk n) tendsto_const_nhds
    (fun k => cnk_le_two_ghDist n k) (fun k => two_ghDist_le_pi n k)

/-- The lower bounds of Table 1: `2πℓ/(2ℓ+1)` for `n = 1` and `k ∈ {2ℓ, 2ℓ + 1}`, and
`r_n ≤ c_{n,k} ≤ 2 d_GH(Sⁿ, S^k)` for `k > n ≥ 1`. -/
theorem table_1_lower :
    (∀ l : ℕ, 0 < l →
      2 * π * l / (2 * (l : ℝ) + 1) ≤
        2 * GromovHausdorff.ghDist (GeoSphere 1) (GeoSphere (2 * l)) ∧
      2 * π * l / (2 * (l : ℝ) + 1) ≤
        2 * GromovHausdorff.ghDist (GeoSphere 1) (GeoSphere (2 * l + 1))) ∧
    ∀ n k : ℕ, 1 ≤ n → n < k → simplexAngle n ≤ cnk n k ∧
      cnk n k ≤ 2 * GromovHausdorff.ghDist (GeoSphere n) (GeoSphere k) :=
  ⟨remark_5_5_circle, fun _ _ hn hk =>
    ⟨(le_max_left _ _).trans (remark_5_5 hn hk), cnk_le_two_ghDist _ _⟩⟩

/-- The entry `2 d_GH(S¹, S²) = 2π/3` of Table 1, from the Main Theorem, Theorem 5.1 and
Theorem 1.2. -/
theorem table_1_one_two :
    2 * GromovHausdorff.ghDist (GeoSphere 1) (GeoSphere 2) = 2 * π / 3 := by
  refine le_antisymm (two_ghDist_le 1 le_rfl) ?_
  have h := (cnk_circle 1 one_pos).2
  have e : 2 * π * ((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1) = 2 * π / 3 := by norm_num
  rw [e] at h
  rw [← h]
  exact cnk_le_two_ghDist 1 (2 * 1)

end GHSpheres
