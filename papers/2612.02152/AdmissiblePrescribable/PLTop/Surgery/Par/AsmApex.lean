module

public import AdmissiblePrescribable.PLTop.Surgery.SAsmHyp
public import AdmissiblePrescribable.PLTop.Surgery.SChoices
public import AdmissiblePrescribable.PLTop.Surgery.Par.SGSidePush
public import AdmissiblePrescribable.PLTop.Surgery.Par.SGSideStraight
public import AdmissiblePrescribable.PLTop.Surgery.Par.S5Push

@[expose] public section

/-!
# C1♭ assembly: the choices and the apex

`SBox.Pre.exists_pre_apex`: for every bundle `H : ConeHyp d p q k`, the phase-1 choices
`P` (`exists_pre`) fit `H`, and some apex `c′` satisfies `P.ApexOK H c′ δ`.
* `q ≤ d − 3`: the bent-path oracle and the generic apex near `c` (`exists_apex_generic`);
* `q = d − 2`: the straight-path oracle with the push (`exists_gside_straight_oracle`), the
  given apex `c′ = c`, and `S5.exists_cone_dist_of_push`.
The margin: a `2κ`-neighbourhood of the original cone lies in `{h < 0}`; the polygons are within
`κ/2` of the circle (the push is `≤ Cd · T/4`, the bent path within `κ/4`), and `Cd · T < κ`.
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace AdmissiblePrescribable

namespace S5

/-- **The displacement is bounded linearly** (for every `z`). -/
theorem Steps.exists_disp_le_norm {d p : ℕ} (S : Steps d p) :
    ∃ Cd, 0 ≤ Cd ∧ ∀ s z, ‖S.disp s z‖ ≤ Cd * ‖z‖ := by
  set A := LinearMap.toContinuousLinearMap (Matrix.mulVecLin S.N₀)
  refine ⟨‖A‖ + ∑ k, ‖S.w k‖, by positivity, fun s z => ?_⟩
  rw [Steps.disp, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (A.le_opNorm z) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact (abs_clampS_le (S.ramp_nonneg k s)).trans
    ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm z (S.col k))

theorem mulVec_cons_one {d n : ℕ} (M : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    M *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℝ) = Push.col0 M := by
  ext a
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Push.col0]

theorem col0_ncol {d p n : ℕ} (L : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) (s : ℝ) (e : Fin p → ℝ)
    (H : Matrix (Fin p) (Fin n) ℝ) :
    Push.col0 (LinearMap.toMatrix' L * ncol s e H) = L (s • e) := by
  rw [← mulVec_cons_one, ← Matrix.mulVec_mulVec, ncol_mulVec, LinearMap.toMatrix'_mulVec]
  simp

theorem isCompact_segment_fin {n : ℕ} (a b : Fin n → ℝ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image
    (AffineMap.continuous_of_finiteDimensional (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] _))

/-- **The margin around the cone.** If a `2κ`-neighbourhood of `cone(c, Λ)` is in `{h < 0}`, the
apex `c′` is within `κ/4` of `c` and every base point is within `κ/2` of `Λ`, then a
`κ`-neighbourhood of `cone(c′, B)` is in `{h < 0}`. -/
theorem margin_of_near {d : ℕ} {h : (Fin d → ℝ) → ℝ} {c c' : Fin d → ℝ}
    {Λ B : Set (Fin d → ℝ)} {κ : ℝ}
    (hthick : ∀ z, ∀ y ∈ coneOver c Λ, dist z y < 2 * κ → h z < 0)
    (hcc : dist c' c ≤ κ / 4) (hB : ∀ p ∈ B, ∃ x ∈ Λ, dist p x < κ / 2) :
    ∀ y ∈ coneOver c' B, ∀ z, dist z y < κ → h z < 0 := by
  rintro _ ⟨p, hp, t, ht, rfl⟩ z hz
  obtain ⟨x, hx, hpx⟩ := hB p hp
  have h1 := dist_lineMap_le (c := c') (c' := c) (w := p) (w' := x) ht
  have h2 := dist_triangle z (AffineMap.lineMap c' p t) (AffineMap.lineMap c x t)
  have hκ : 0 < κ := lt_of_le_of_lt dist_nonneg hz
  exact hthick z _ ⟨x, hx, t, ht, rfl⟩ (by linarith)

theorem norm_cons_le {n : ℕ} (a : ℝ) : ‖(Fin.cons a 0 : Fin (n + 1) → ℝ)‖ ≤ |a| :=
  (pi_norm_le_iff_of_nonneg (abs_nonneg a)).2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

theorem cons_eq_smul {n : ℕ} (a : ℝ) : (Fin.cons a 0 : Fin (n + 1) → ℝ) = a • Fin.cons 1 0 := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

end S5

namespace SBox

namespace Pre

/-- The `α`-polygon is `λ_F` at parameters in `[T/4, 1 − T/4]`. -/
theorem polyA_eq {k nN q d p : ℕ} (P : Pre k nN q d p) {F : (Fin p → ℝ) → Fin d → ℝ}
    {uX uY : Fin p → ℝ} (hF : P.F = F) (huX : P.uX = uX) (he : P.e = uY - uX) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    polygon P.Na P.ba P.Pa r = F (AffineMap.lineMap uX uY (P.T / 4 + r * (1 - 2 * (P.T / 4)))) ∧
      P.T / 4 + r * (1 - 2 * (P.T / 4)) ∈ Icc (P.T / 4) (1 - P.T / 4) := by
  refine ⟨by rw [P.hpolyA r hr, hF, huX, he, S5.lineMap_eq_add], ?_, ?_⟩
  · have := P.hT1; nlinarith [hr.1]
  · have := P.hT1; have := P.hT; nlinarith [hr.2]

/-- The push part of the `β̂`-polygon is at most `Cd · T / 4`. -/
theorem norm_push_le {k nN q d p : ℕ} (P : Pre k nN q d p) {Cd : ℝ}
    (hCd : ∀ s z, ‖P.S.disp s z‖ ≤ Cd * ‖z‖) (hCd0 : 0 ≤ Cd) (r : ℝ) :
    ‖P.εc • P.S.disp r (Fin.cons (-(P.T / 4) / P.εc) 0)‖ ≤ Cd * (P.T / 4) := by
  rw [norm_smul, Real.norm_of_nonneg P.hεc.le]
  have h1 := hCd r (Fin.cons (-(P.T / 4) / P.εc) 0)
  have h2 := S5.norm_cons_le (n := nN) (-(P.T / 4) / P.εc)
  rw [abs_div, abs_neg, abs_of_pos (by linarith [P.hT] : (0 : ℝ) < P.T / 4),
    abs_of_pos P.hεc] at h2
  calc P.εc * ‖P.S.disp r (Fin.cons (-(P.T / 4) / P.εc) 0)‖
      ≤ P.εc * (Cd * (P.T / 4 / P.εc)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCd0)) P.hεc.le
    _ = Cd * (P.T / 4) := by have := P.hεc.ne'; field_simp

set_option maxHeartbeats 1000000 in
/-- **`exists_pre_apex`, with control of the path apex `cg`**: the midpoint (`q = d − 2`), or
within any prescribed `εg'` of it (`q ≤ d − 3`). -/
theorem exists_pre_apex_gen {d p q k : ℕ} (H : ConeHyp d p q k) {εg' : ℝ} (hεg' : 0 < εg') :
    ∃ P : Pre k (d - q - 1) q d p, P.Fits H ∧
      (P.cg = midpoint ℝ H.vX H.vY ∨ dist P.cg (midpoint ℝ H.vX H.vY) < εg') ∧
      ∃ c' δ, P.ApexOK H c' δ := by
  classical
  have hhc : Continuous H.h := continuousOn_univ.1 H.hh.continuousOn
  have hFc : ContinuousOn H.F (unitCube p) := H.hF.continuousOn
  have hGc : ContinuousOn H.G (unitCube q) := H.hG.continuousOn
  have hsegF : segment ℝ H.uX H.uY ⊆ unitCube p :=
    (convex_unitCube p).segment_subset (interior_subset H.huX) (interior_subset H.huY)
  have hsegGi : segment ℝ H.vX H.vY ⊆ interior (unitCube q) :=
    (convex_unitCube q).interior.segment_subset H.hvX H.hvY
  set Λ := H.F '' segment ℝ H.uX H.uY ∪ H.G '' segment ℝ H.vX H.vY with hΛ
  have hΛc : IsCompact Λ :=
    ((S5.isCompact_segment_fin _ _).image_of_continuousOn (hFc.mono hsegF)).union
      ((S5.isCompact_segment_fin _ _).image_of_continuousOn
        (hGc.mono (hsegGi.trans interior_subset)))
  -- the margin of the original cone
  obtain ⟨κ₂, hκ₂, hκ₂U⟩ := exists_thick (isCompact_coneOver H.c hΛc)
    (isOpen_lt hhc continuous_const) H.hcone
  set κ := κ₂ / 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hthick : ∀ z, ∀ y ∈ coneOver H.c Λ, dist z y < 2 * κ → H.h z < 0 :=
    fun z y hy hzy => hκ₂U z y hy (by rw [hκdef] at hzy; linarith)
  -- the displacement bound of any steps
  let Cd : ∀ {nN : ℕ}, Steps d (nN + 1) → ℝ := fun S => Classical.choose (S5.Steps.exists_disp_le_norm S)
  have hCd0 : ∀ {nN : ℕ} (S : Steps d (nN + 1)), 0 ≤ Cd S := fun S =>
    (Classical.choose_spec (S5.Steps.exists_disp_le_norm S)).1
  have hCd : ∀ {nN : ℕ} (S : Steps d (nN + 1)), ∀ s z, ‖S.disp s z‖ ≤ Cd S * ‖z‖ := fun S =>
    (Classical.choose_spec (S5.Steps.exists_disp_le_norm S)).2
  have hΛF : ∀ t ∈ Icc (0 : ℝ) 1, H.F (AffineMap.lineMap H.uX H.uY t) ∈ Λ := fun t ht =>
    Or.inl ⟨_, by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩, rfl⟩
  have hΛG : ∀ t ∈ Icc (0 : ℝ) 1, H.G (AffineMap.lineMap H.vX H.vY t) ∈ Λ := fun t ht =>
    Or.inr ⟨_, by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩, rfl⟩
  have hαG : ∀ {P : Pre k (d - q - 1) q d p}, P.F = H.F → P.uX = H.uX → P.e = H.uY - H.uX →
      P.G = H.G → P.h = H.h → ∀ r ∈ Icc (0 : ℝ) 1, ∀ v ∈ unitCube q, P.h (P.G v) ≤ 0 →
        P.G v ≠ polygon P.Na P.ba P.Pa r := by
    intro P hF huX he hG hh r hr v hv hhv heq
    obtain ⟨hpa, ht⟩ := P.polyA_eq hF huX he hr
    have ht' : P.T / 4 + r * (1 - 2 * (P.T / 4)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by linarith [P.hT]) ht.1, lt_of_le_of_lt ht.2 (by linarith [P.hT])⟩
    rw [hpa, hG] at heq
    rw [hh, hG] at hhv
    exact S5.lineF_not_mem_G (interior_subset H.huX) (interior_subset H.huY) H.hFX H.hFY H.hGX
      H.hGY H.hρ H.hAFX H.hAFY H.hAGX H.hAGY (interior_subset H.hvX) (interior_subset H.hvY)
      H.hmeet H.htX H.htY ht' (H.hcone (subset_coneOver _ _ (hΛF _ ⟨ht'.1.le, ht'.2.le⟩))).le
      ⟨v, ⟨hv, hhv⟩, heq⟩
  have hCdT : ∀ {P : Pre k (d - q - 1) q d p}, P.T < κ / (4 * (Cd P.S + 1)) →
      Cd P.S * P.T < κ / 4 := by
    intro P hT
    have := hCd0 P.S
    rw [lt_div_iff₀ (by positivity)] at hT
    nlinarith [P.hT]
  have hdist_add : ∀ a w b : Fin d → ℝ, dist (a + w) b ≤ dist a b + ‖w‖ := fun a w b => by
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖a + w - b‖ = ‖(a - b) + w‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rcases (by have := H.hqd; omega : q + 3 ≤ d ∨ q + 2 = d) with hq3 | hq2
  · -- `q ≤ d − 3`: the bent path and a generic apex
    obtain ⟨ηG, hηG, hηGu⟩ := exists_unif (isCompact_unitCube q) hGc (ε := κ / 4) (by positivity)
    obtain ⟨θc, hθc, hθcI⟩ :=
      exists_thick (S5.isCompact_segment_fin H.vX H.vY) isOpen_interior hsegGi
    obtain ⟨P, -, hPT, hPcg, hh, hF, hG, huX, he, hX, hY, hvX, hvY, hLFX, hLFY, hLGX, hLGY⟩ :=
      exists_pre H.hpd H.hqd H.hpq H.hk H.hh H.hF H.hFinj H.hG H.hGinj H.huX H.huY H.hvX H.hvY
        H.hFX H.hFY H.hGX H.hGY H.hρ H.hρXY H.hAFXi H.hAFYi H.hAGXi H.hAGYi H.hAFX H.hAFY H.hAGX
        H.hAGY H.hsupX H.hsupY H.htX H.htY H.hsX H.hsY (fun _ _ => True)
        (exists_gside_oracle H.G H.vX H.vY) H.hcone
        (fun {nN} _ S => κ / (4 * (Cd S + 1))) (fun _ S => by have := hCd0 S; positivity)
        (εg := min (min ηG θc) εg') (lt_min (lt_min hηG hθc) hεg')
    have hFits : P.Fits H := ⟨hh, hF, hG, huX, he, hX, hY, hvX, hvY, hLFX, hLFY, hLGX, hLGY⟩
    refine ⟨P, hFits, Or.inr (lt_of_lt_of_le hPcg (min_le_right _ _)), ?_⟩
    obtain ⟨c', hc'b, δ, hδ, hδd⟩ := P.exists_apex_generic hq3 (hαG hF huX he hG hh) H.c
      (r := κ / 4) (by positivity)
    have hCdT' := hCdT hPT
    refine ⟨c', δ, ⟨hδ, fun y hy v hv => ?_, κ, hκ, Cd P.S, hCd P.S, by linarith, ?_⟩⟩
    · have := hδd y hy v hv.1 (by rw [hh, hG]; exact hv.2)
      rwa [hG] at this
    · refine S5.margin_of_near hthick (le_of_lt (mem_ball.1 hc'b)) ?_
      rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · obtain ⟨hpa, ht⟩ := P.polyA_eq hF huX he hr
        refine ⟨_, hΛF _ ⟨le_trans (by linarith [P.hT]) ht.1, le_trans ht.2 (by linarith [P.hT])⟩,
          ?_⟩
        rw [hpa, dist_self]; positivity
      · refine ⟨H.G (AffineMap.lineMap H.vX H.vY r), hΛG r hr, ?_⟩
        rw [P.hpolyB r hr, hG, hvX, hvY]
        have hap : dist (apexPath H.vX P.cg H.vY r) (AffineMap.lineMap H.vX H.vY r) <
            min ηG θc := by
          refine (dist_apexPath_le _ _ _ hr).trans_lt ?_
          rw [← dist_eq_norm]; exact lt_of_lt_of_le hPcg (min_le_left _ _)
        have hlseg : AffineMap.lineMap H.vX H.vY r ∈ segment ℝ H.vX H.vY := by
          rw [segment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩
        have hain : apexPath H.vX P.cg H.vY r ∈ unitCube q :=
          interior_subset (hθcI _ _ hlseg (hap.trans_le (min_le_right _ _)))
        have hG4 := hηGu _ hain _ (interior_subset (hsegGi hlseg))
          (hap.trans_le (min_le_left _ _))
        have hpush := P.norm_push_le (hCd P.S) (hCd0 P.S) r
        have := hdist_add (H.G (apexPath H.vX P.cg H.vY r))
          (P.εc • P.S.disp r (Fin.cons (-(P.T / 4) / P.εc) 0)) (H.G (AffineMap.lineMap H.vX H.vY r))
        linarith
  · -- `q = d − 2`: the straight path, the push, the given apex
    obtain ⟨s₁, hs₁, ε, hε, hpush⟩ := S5.exists_cone_dist_of_push H.hh H.hF H.hG H.hGinj H.huX
      H.huY H.hvX H.hvY H.hFX H.hFY H.hGX H.hGY H.hρ H.hAGXi H.hAGYi H.hAFX H.hAFY H.hAGX H.hAGY
      H.hmeet H.htX H.htY H.hcone H.hH H.hB H.hN2
    obtain ⟨μ₀, hμ₀, hμ₀'⟩ := hpush 1 one_pos
    set aX := H.AFX.linear (H.uY - H.uX)
    set aY := -H.AFY.linear (H.uY - H.uX)
    -- the oracle's hypotheses
    have hself : ∀ Z : Fin d → ℝ, dist Z Z < H.ρ := fun Z => by rw [dist_self]; exact H.hρ
    have hAFX' : ∀ᶠ u in 𝓝 H.uX, H.F u = H.AFX u :=
      H.hAFX _ (interior_subset H.huX) (by rw [H.hFX]; exact hself _)
    have hAFY' : ∀ᶠ u in 𝓝 H.uY, H.F u = H.AFY u :=
      H.hAFY _ (interior_subset H.huY) (by rw [H.hFY]; exact hself _)
    have hAFX0 : H.AFX H.uX = H.X := hAFX'.self_of_nhds ▸ H.hFX
    have hAFY0 : H.AFY H.uY = H.Y := hAFY'.self_of_nhds ▸ H.hFY
    obtain ⟨τX, hτX, hτX'⟩ := S5.exists_affine_along (w := H.uY - H.uX) hAFX'
    obtain ⟨τY, hτY, hτY'⟩ := S5.exists_affine_along (w := H.uX - H.uY) hAFY'
    have hHG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ unitCube q, H.h (H.G y) ≤ 0 →
        H.G (AffineMap.lineMap H.vX H.vY s) + ρ • (H.c - H.G (AffineMap.lineMap H.vX H.vY s)) ≠
          H.G y := fun s hs ρ hρ y hy hhy heq =>
      H.hH _ (hΛG s hs) ρ ⟨hρ.1, hρ.2.le⟩ ⟨y, ⟨hy, hhy⟩, heq.symm⟩
    have hHX : ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ unitCube q,
        H.h (H.G y) ≤ 0 → (H.G H.vX + τ • aX) + ρ • (H.c - (H.G H.vX + τ • aX)) ≠ H.G y := by
      refine ⟨min τX 1, lt_min hτX one_pos, fun τ hτ ρ hρ y hy hhy heq => ?_⟩
      have habs : |τ| < τX := by
        rw [abs_of_pos hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_left _ _)
      have hF : H.G H.vX + τ • aX = H.F (AffineMap.lineMap H.uX H.uY τ) := by
        rw [S5.lineMap_eq_add, hτX' τ habs, hAFX0, H.hGX]
      rw [hF] at heq
      exact H.hH _ (hΛF τ ⟨hτ.1.le, (lt_of_lt_of_le hτ.2 (min_le_right _ _)).le⟩) ρ ⟨hρ.1, hρ.2.le⟩
        ⟨y, ⟨hy, hhy⟩, heq.symm⟩
    have hHY : ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ unitCube q,
        H.h (H.G y) ≤ 0 → (H.G H.vY + τ • aY) + ρ • (H.c - (H.G H.vY + τ • aY)) ≠ H.G y := by
      refine ⟨min τY 1, lt_min hτY one_pos, fun τ hτ ρ hρ y hy hhy heq => ?_⟩
      have habs : |τ| < τY := by
        rw [abs_of_pos hτ.1]; exact lt_of_lt_of_le hτ.2 (min_le_left _ _)
      have hF : H.G H.vY + τ • aY = H.F (AffineMap.lineMap H.uX H.uY (1 - τ)) := by
        rw [S5.lineMap_eq_add', sub_sub_cancel, hτY' τ habs, hAFY0, H.hGY]
        congr 1
        simp only [aY]
        rw [show H.uX - H.uY = -(H.uY - H.uX) by abel, map_neg, smul_neg]
      rw [hF] at heq
      have hτ1 := lt_of_lt_of_le hτ.2 (min_le_right _ _)
      exact H.hH _ (hΛF (1 - τ) ⟨by linarith, by linarith [hτ.1]⟩) ρ ⟨hρ.1, hρ.2.le⟩
        ⟨y, ⟨hy, hhy⟩, heq.symm⟩
    obtain ⟨σX, hσX, hσXG⟩ := Metric.eventually_nhds_iff_ball.1
      (H.hAGX _ (interior_subset H.hvX) (by rw [H.hGX]; exact hself _))
    obtain ⟨σY, hσY, hσYG⟩ := Metric.eventually_nhds_iff_ball.1
      (H.hAGY _ (interior_subset H.hvY) (by rw [H.hGY]; exact hself _))
    obtain ⟨P, ⟨hmid, hgood⟩, hPT, -, hh, hF, hG, huX, he, hX, hY, hvX, hvY, hLFX, hLFY, hLGX,
        hLGY⟩ :=
      exists_pre H.hpd H.hqd H.hpq H.hk H.hh H.hF H.hFinj H.hG H.hGinj H.huX H.huY H.hvX H.hvY
        H.hFX H.hFY H.hGX H.hGY H.hρ H.hρXY H.hAFXi H.hAFYi H.hAGXi H.hAGYi H.hAFX H.hAFY H.hAGX
        H.hAGY H.hsupX H.hsupY H.htX H.htY H.hsX H.hsY _
        (exists_gside_straight_oracle (k := k) hq2 H.hN2 hhc
          (fun s hs => H.hcone (subset_coneOver _ _ (hΛG s hs))) hHG hHX hHY H.hB
          (lt_min hσX hσY) (fun x hx => hσXG x (ball_subset_ball (min_le_left _ _) hx))
          (fun x hx => hσYG x (ball_subset_ball (min_le_right _ _) hx))
          (fun w hw => H.htX ⟨w, hw⟩)
          (fun w hw => H.htY ⟨-w, by rw [map_neg, hw]; simp [aY]⟩) hs₁ hε)
        H.hcone
        (fun {nN} _ S => min (κ / (4 * (Cd S + 1))) (4 * μ₀))
        (fun _ S => lt_min (by have := hCd0 S; positivity) (by positivity))
        (εg := 1) one_pos
    have hFits : P.Fits H := ⟨hh, hF, hG, huX, he, hX, hY, hvX, hvY, hLFX, hLFY, hLGX, hLGY⟩
    refine ⟨P, hFits, Or.inl hmid, ?_⟩
    have hCdT' := hCdT (lt_of_lt_of_le hPT (min_le_left _ _))
    -- the push
    have hgood' := hgood (by rw [P.hS0, S5.col0_ncol, hLFX, he, neg_one_smul, map_neg])
      (by rw [P.hS1, S5.col0_ncol, hLFY, he, one_smul]; simp [aY])
    set μ := P.T / 4 with hμdef
    have hμ0 : 0 < μ := by have := P.hT; positivity
    have hμμ₀ : μ ≤ μ₀ := by
      have := lt_of_lt_of_le hPT (min_le_right _ _); simp only [hμdef]; linarith
    have hμεc : μ ≤ P.εc := by have := P.hTεc; have := P.hT; simp only [hμdef]; linarith
    set n : ℝ → Fin d → ℝ := fun r => (P.εc / μ) • P.S.disp r (Fin.cons (-μ / P.εc) 0)
    have hz1 : ∀ i, |(Fin.cons (-μ / P.εc) 0 : Fin (d - q - 1 + 1) → ℝ) i| ≤ 1 := fun i => by
      refine Fin.cases ?_ (fun j => by simp) i
      simp only [Fin.cons_zero]
      rw [abs_div, abs_neg, abs_of_pos hμ0, abs_of_pos P.hεc, div_le_one P.hεc]
      exact hμεc
    have hnmem : ∀ r ∈ Icc (0 : ℝ) 1, n r ∈ {x | ∃ A ∈ P.S.frames r, x = -Push.col0 A} := by
      intro r hr
      obtain ⟨A, hA, hdA⟩ := P.S.disp_mem P.hab r hz1
      refine ⟨A, hA, ?_⟩
      simp only [n]
      rw [hdA, S5.cons_eq_smul, Matrix.mulVec_smul, S5.mulVec_cons_one, smul_smul,
        show P.εc / μ * (-μ / P.εc) = -1 by field_simp; rw [div_self P.hεc.ne'], neg_one_smul]
    have hpOK : S5.PushOK H.G H.vX H.vY H.c aX aY s₁ ε 1 n :=
      S5.pushOK_of_good (Good := fun r => {x | ∃ A ∈ P.S.frames r, x = -Push.col0 A})
        (fun r hr x ⟨A, hA, hx⟩ => by rw [hx]; exact hgood' r hr A hA) hnmem
    obtain ⟨δ, hδ, hδd⟩ := hμ₀' μ ⟨hμ0, hμμ₀⟩ n hpOK (P.T / 4) (1 - P.T / 4)
      (by have := P.hT; positivity) (by have := P.hT; linarith)
    have hpolyB : ∀ r ∈ Icc (0 : ℝ) 1, polygon P.Nb P.bb P.Pb r =
        H.G (AffineMap.lineMap H.vX H.vY r) + μ • n r := by
      intro r hr
      rw [P.hpolyB r hr, hG, hvX, hvY, hmid, apexPath_midpoint]
      simp only [n, hμdef]
      rw [smul_smul, mul_div_cancel₀ _ (by have := P.hT; positivity : P.T / 4 ≠ 0), neg_div]
    refine ⟨H.c, δ, ⟨hδ, fun y hy v hv => ?_, κ, hκ, Cd P.S, hCd P.S, by linarith, ?_⟩⟩
    · refine hδd y (coneOver_mono _ ?_ hy) _ ⟨v, hv, rfl⟩
      rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · obtain ⟨hpa, ht⟩ := P.polyA_eq hF huX he hr
        exact Or.inl ⟨_, ht, hpa.symm⟩
      · exact Or.inr ⟨r, hr, (hpolyB r hr).symm⟩
    · refine S5.margin_of_near hthick (by rw [dist_self]; positivity) ?_
      rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · obtain ⟨hpa, ht⟩ := P.polyA_eq hF huX he hr
        refine ⟨_, hΛF _ ⟨le_trans (by linarith [P.hT]) ht.1, le_trans ht.2 (by linarith [P.hT])⟩,
          ?_⟩
        rw [hpa, dist_self]; positivity
      · refine ⟨H.G (AffineMap.lineMap H.vX H.vY r), hΛG r hr, ?_⟩
        rw [P.hpolyB r hr, hG, hvX, hvY, hmid, apexPath_midpoint]
        have hpush := P.norm_push_le (hCd P.S) (hCd0 P.S) r
        have := hdist_add (H.G (AffineMap.lineMap H.vX H.vY r))
          (P.εc • P.S.disp r (Fin.cons (-(P.T / 4) / P.εc) 0))
          (H.G (AffineMap.lineMap H.vX H.vY r))
        rw [dist_self] at this
        linarith

/-- **The oracle, the choices and the apex.** -/
theorem exists_pre_apex {d p q k : ℕ} (H : ConeHyp d p q k) :
    ∃ P : Pre k (d - q - 1) q d p, P.Fits H ∧ ∃ c' δ, P.ApexOK H c' δ := by
  obtain ⟨P, hP, -, h⟩ := exists_pre_apex_gen H one_pos
  exact ⟨P, hP, h⟩

end Pre

end SBox

end AdmissiblePrescribable
