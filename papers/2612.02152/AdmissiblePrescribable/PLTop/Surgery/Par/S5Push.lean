module

public import AdmissiblePrescribable.PLTop.Surgery.Par.S5Clear

@[expose] public section

/-!
# The cone of the body is off `G(b_G)`, for a push satisfying `PushOK` (`q = d − 2`)

`S5.exists_cone_dist_of_push`: from the hypotheses of `SurgeryCone` (including H′, (B), (N2)),
there are `s₁, ε > 0` such that for every `M > 0` there is `μ₀ > 0` with: for `μ ≤ μ₀` and every
push `n` with `PushOK … s₁ ε M n`, the cone from `c` over a compact piece of `λ_F(0, 1)` and the
pushed curve `λ_G s + μ n s` is at positive distance from `G(b_G)`.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable

namespace S5

variable {p q d : ℕ}

/-- Near an end, `F` is affine along the segment. -/
theorem exists_affine_along {F : (Fin p → ℝ) → Fin d → ℝ} {A : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    {u w : Fin p → ℝ} (hA : ∀ᶠ u' in 𝓝 u, F u' = A u') :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, |τ| < τ₁ → F (u + τ • w) = A u + τ • A.linear w := by
  have hc : ContinuousAt (fun τ : ℝ => u + τ • w) 0 := by fun_prop
  have := hc.preimage_mem_nhds (t := {v | F v = A v}) (by rw [zero_smul, add_zero]; exact hA)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 this
  refine ⟨ε, hε, fun τ hτ => ?_⟩
  have h := hεs (show τ ∈ Metric.ball (0 : ℝ) ε by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hτ)
  simp only [mem_preimage, mem_ofPred_eq] at h
  rw [h, Loc.A_apply, map_smul]

theorem lineMap_eq_add (x y : Fin p → ℝ) (s : ℝ) :
    AffineMap.lineMap x y s = x + s • (y - x) := by
  rw [AffineMap.lineMap_apply_module']; abel

theorem lineMap_eq_add' (x y : Fin p → ℝ) (s : ℝ) :
    AffineMap.lineMap x y s = y + (1 - s) • (x - y) := by
  rw [AffineMap.lineMap_apply_module']; module

/-- **The cone over `λ_F` and the pushed curve is off `G(b_G)`** (`q = d − 2`; the `PushOK`
target). -/
theorem exists_cone_dist_of_push {h : (Fin d → ℝ) → ℝ}
    {F : (Fin p → ℝ) → Fin d → ℝ} {G : (Fin q → ℝ) → Fin d → ℝ}
    (hhpl : TauCeti.IsPiecewiseAffineOn h univ)
    (hFpl : TauCeti.IsPiecewiseAffineOn F (unitCube p))
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q))
    (hGinj : InjOn G {v | v ∈ unitCube q ∧ h (G v) ≤ 0})
    {X Y : Fin d → ℝ} {uX uY : Fin p → ℝ} {vX vY : Fin q → ℝ}
    (huX : uX ∈ interior (unitCube p)) (huY : uY ∈ interior (unitCube p))
    (hvX : vX ∈ interior (unitCube q)) (hvY : vY ∈ interior (unitCube q))
    (hFX : F uX = X) (hFY : F uY = Y) (hGX : G vX = X) (hGY : G vY = Y)
    {ρ : ℝ} {AFX AFY : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ} {AGX AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    (hρ : 0 < ρ) (hAGXi : Function.Injective AGX.linear) (hAGYi : Function.Injective AGY.linear)
    (hFaX : ∀ u ∈ unitCube p, dist (F u) X < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFX u')
    (hFaY : ∀ u ∈ unitCube p, dist (F u) Y < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFY u')
    (hGaX : ∀ v ∈ unitCube q, dist (G v) X < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGX v')
    (hGaY : ∀ v ∈ unitCube q, dist (G v) Y < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGY v')
    (hmeet : ∀ u ∈ unitCube p, h (F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 → F u = G v →
      dist (F u) X < ρ ∨ dist (F u) Y < ρ)
    (hlX : AFX.linear (uY - uX) ∉ LinearMap.range AGX.linear)
    (hlY : AFY.linear (uY - uX) ∉ LinearMap.range AGY.linear)
    {c : Fin d → ℝ}
    (hcone : coneOver c (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) ⊆ {z | h z < 0})
    (hH : ∀ x ∈ F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY, ∀ r ∈ Ioc (0 : ℝ) 1,
      x + r • (c - x) ∉ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0})
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
      U ⊆ unitCube q → EqOn G A U → c ∉ Set.range A)
    (hN2 : ∀ v ∈ segment ℝ vX vY, ∃ U ∈ 𝓝 v, ∃ (A₁ A₂ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ)
      (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ), φ.linear (vY - vX) ≠ 0 ∧ φ v = 0 ∧
      (∀ w ∈ U, 0 ≤ φ w → G w = A₁ w) ∧ (∀ w ∈ U, φ w ≤ 0 → G w = A₂ w)) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, 0 < M → ∃ μ₀ : ℝ, 0 < μ₀ ∧
      ∀ μ ∈ Ioc (0 : ℝ) μ₀, ∀ n : ℝ → Fin d → ℝ,
      PushOK G vX vY c (AFX.linear (uY - uX)) (-AFY.linear (uY - uX)) s₁ ε M n →
      ∀ τa τb : ℝ, 0 < τa → τb < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ coneOver c ((fun τ => F (AffineMap.lineMap uX uY τ)) '' Icc τa τb ∪
          (fun s => G (AffineMap.lineMap vX vY s) + μ • n s) '' Icc 0 1),
        ∀ v ∈ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0}, δ ≤ dist y v := by
  set bG := {v | v ∈ unitCube q ∧ h (G v) ≤ 0}
  set K := G '' bG
  set aX := AFX.linear (uY - uX)
  set aY := -AFY.linear (uY - uX)
  set lam : ℝ → Fin d → ℝ := fun s => G (AffineMap.lineMap vX vY s)
  have hGc : ContinuousOn G (unitCube q) := hGpl.continuousOn
  have hFc : ContinuousOn F (unitCube p) := hFpl.continuousOn
  have hhc : Continuous h := continuousOn_univ.1 hhpl.continuousOn
  have hbGc : IsCompact bG := (isCompact_unitCube q).of_isClosed_subset
    ((hhc.comp_continuousOn hGc).preimage_isClosed_of_isClosed (isCompact_unitCube q).isClosed
      isClosed_Iic) fun u hu => hu.1
  have hKc : IsCompact K := hbGc.image_of_continuousOn (hGc.mono fun v hv => hv.1)
  -- membership in the circle
  have hsegG : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap vX vY s ∈ segment ℝ vX vY := fun s hs => by
    rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
  have hsegF : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap uX uY s ∈ segment ℝ uX uY := fun s hs => by
    rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
  have hnbG : ∀ s ∈ Icc (0 : ℝ) 1, bG ∈ 𝓝 (AffineMap.lineMap vX vY s) := by
    intro s hs
    have hi : AffineMap.lineMap vX vY s ∈ interior (unitCube q) :=
      (convex_unitCube q).interior.segment_subset hvX hvY (hsegG s hs)
    have hneg : h (G (AffineMap.lineMap vX vY s)) < 0 :=
      hcone (subset_coneOver _ _ (Or.inr ⟨_, hsegG s hs, rfl⟩))
    have hca : ContinuousAt (fun v => h (G v)) (AffineMap.lineMap vX vY s) :=
      hhc.continuousAt.comp (hGc.continuousAt (mem_interior_iff_mem_nhds.1 hi))
    filter_upwards [mem_interior_iff_mem_nhds.1 hi, hca.eventually (gt_mem_nhds hneg)] with v h1 h2
    exact ⟨h1, h2.le⟩
  -- linear clearance along `λ_G`
  obtain ⟨κ₀, hκ₀, hLC⟩ := exists_clearance_of_surgeryCone (F := F) (uX := uX) (uY := uY)
    hhpl hGpl hGinj hvX hvY hcone hH hB hN2
  -- the wedge at `X`
  have hvXc : vX ∈ unitCube q := interior_subset hvX
  have hvYc : vY ∈ unitCube q := interior_subset hvY
  have hself : ∀ Z : Fin d → ℝ, dist Z Z < ρ := fun Z => by rw [dist_self]; exact hρ
  have hAGX : ∀ᶠ v in 𝓝 vX, G v = AGX v := hGaX vX hvXc (by rw [hGX]; exact hself X)
  have hAGY : ∀ᶠ v in 𝓝 vY, G v = AGY v := hGaY vY hvYc (by rw [hGY]; exact hself Y)
  have hAFX : ∀ᶠ u in 𝓝 uX, F u = AFX u := hFaX uX (interior_subset huX) (by rw [hFX]; exact hself X)
  have hAFY : ∀ᶠ u in 𝓝 uY, F u = AFY u := hFaY uY (interior_subset huY) (by rw [hFY]; exact hself Y)
  have hAFX0 : AFX uX = X := hAFX.self_of_nhds ▸ hFX
  have hAFY0 : AFY uY = Y := hAFY.self_of_nhds ▸ hFY
  obtain ⟨τX, hτX, hτX'⟩ := exists_affine_along (w := uY - uX) hAFX
  obtain ⟨τY, hτY, hτY'⟩ := exists_affine_along (w := uX - uY) hAFY
  set τ₁X := min (τX / 2) 1
  set τ₁Y := min (τY / 2) 1
  have hFXpt : ∀ τ ∈ Icc (0 : ℝ) τ₁X, X + τ • aX = F (AffineMap.lineMap uX uY τ) := by
    intro τ hτ
    have habs : |τ| < τX := by
      rw [abs_of_nonneg hτ.1]; linarith [hτ.2.trans (min_le_left _ _)]
    rw [lineMap_eq_add, hτX' τ habs, hAFX0]
  have hFYpt : ∀ τ ∈ Icc (0 : ℝ) τ₁Y, Y + τ • aY = F (AffineMap.lineMap uX uY (1 - τ)) := by
    intro τ hτ
    have habs : |τ| < τY := by
      rw [abs_of_nonneg hτ.1]; linarith [hτ.2.trans (min_le_left _ _)]
    rw [lineMap_eq_add', sub_sub_cancel, hτY' τ habs, hAFY0]
    congr 1
    simp only [aY]
    rw [show uX - uY = -(uY - uX) by abel, map_neg, smul_neg]
  obtain ⟨σX, hσX, τ₀X, hτ₀X, κX, hκX, hwX⟩ := wedge_at_end (G := G) (bG := bG) (Z := X)
    (c := c) (a := aX) (vZ := vX) (w := vY - vX) (AZ := AGX) (σ₁ := 1) (τ₁ := τ₁X)
    hρ hκ₀ one_pos (lt_min (by positivity) one_pos) hGX (hnbG 0 ⟨le_rfl, zero_le_one⟩ |>
      fun h0 => by simpa using h0)
    (fun v hv hd => (hGaX v hv.1 hd).self_of_nhds) hAGX hAGXi hlX
    (fun τ hτ r hr => by
      rw [hFXpt τ hτ]
      exact hH _ (Or.inl ⟨_, hsegF τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩, rfl⟩) r hr)
    (fun σ hσ θ hθ y hy => by
      have := hLC σ hσ θ hθ y hy; rwa [lineMap_eq_add] at this)
  obtain ⟨σY, hσY, τ₀Y, hτ₀Y, κY, hκY, hwY⟩ := wedge_at_end (G := G) (bG := bG) (Z := Y)
    (c := c) (a := aY) (vZ := vY) (w := vX - vY) (AZ := AGY) (σ₁ := 1) (τ₁ := τ₁Y)
    hρ hκ₀ one_pos (lt_min (by positivity) one_pos) hGY (hnbG 1 ⟨zero_le_one, le_rfl⟩ |>
      fun h0 => by simpa using h0)
    (fun v hv hd => (hGaY v hv.1 hd).self_of_nhds) hAGY hAGYi
    (fun ⟨ξ, hξ⟩ => hlY ⟨-ξ, by rw [map_neg, hξ, neg_neg]⟩)
    (fun τ hτ r hr => by
      rw [hFYpt τ hτ]
      exact hH _ (Or.inl ⟨_, hsegF (1 - τ) ⟨by linarith [hτ.2.trans (min_le_right _ _)],
        by linarith [hτ.1]⟩, rfl⟩) r hr)
    (fun σ hσ θ hθ y hy => by
      have := hLC (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ θ hθ y hy
      rwa [lineMap_eq_add', sub_sub_cancel] at this)
  -- the constants
  set κ := min κ₀ (min κX κY)
  have hκ : 0 < κ := lt_min hκ₀ (lt_min hκX hκY)
  refine ⟨min (1 / 4) (min σX σY), lt_min (by norm_num) (lt_min hσX hσY), κ / 2, by positivity,
    fun M hM => ?_⟩
  refine ⟨min (1 / (2 * M)) (min (τ₀X / (2 * M)) (τ₀Y / (2 * M))), lt_min (by positivity)
    (lt_min (by positivity) (by positivity)), fun μ hμ n hn τa τb hτa hτb => ?_⟩
  have hμ0 : 0 < μ := hμ.1
  have hμM : μ * M ≤ 1 / 2 := by
    have := hμ.2.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hμX : μ * (2 * M) ≤ τ₀X := by
    have := hμ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have hμY : μ * (2 * M) ≤ τ₀Y := by
    have := hμ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  -- the `λ_F` part: H′ and compactness
  set B₁ := (fun τ => F (AffineMap.lineMap uX uY τ)) '' Icc τa τb
  have hB₁c : IsCompact B₁ := isCompact_Icc.image_of_continuousOn (hFc.comp
    (AffineMap.continuous_of_finiteDimensional (AffineMap.lineMap uX uY : ℝ →ᵃ[ℝ] _)).continuousOn
    (fun τ hτ => (convex_unitCube p).segment_subset (interior_subset huX) (interior_subset huY)
      (hsegF τ ⟨hτa.le.trans hτ.1, hτ.2.trans hτb.le⟩)))
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_dist_coneOver_split (Λ' := ∅) (B₂ := ∅) (κ₀ := 0) (m := 1) c
    le_rfl one_pos hH (A := B₁) (fun _ ⟨τ, hτ, hτe⟩ => hτe ▸ Or.inl ⟨_,
      hsegF τ ⟨hτa.le.trans hτ.1, hτ.2.trans hτb.le⟩, rfl⟩)
    (Set.disjoint_left.2 fun _ ⟨τ, hτ, hτe⟩ => hτe ▸ lineF_not_mem_G
      (interior_subset huX) (interior_subset huY) hFX hFY hGX hGY hρ hFaX hFaY hGaX hGaY hvXc hvYc
      hmeet hlX hlY ⟨hτa.trans_le hτ.1, hτ.2.trans_lt hτb⟩
      (hcone (subset_coneOver _ _ (Or.inl ⟨_, hsegF τ ⟨hτa.le.trans hτ.1, hτ.2.trans hτb.le⟩,
        rfl⟩))).le)
    (fun y hy => Or.inl hy) hB₁c hKc (by simp) (by simp) (by intro y hy; exact Or.inl hy)
  -- the pushed part: clearance along `λ_G` and the wedges
  set m := μ * κ / (2 * M)
  have hm : 0 < m := by positivity
  have h₂ := coneOver_dist_general c (K := K) (m := m)
    (B := (fun s => lam s + μ • n s) '' Icc 0 1) (by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, b, ha, hb, hab1, hab2, hend, he₀⟩ := hn s hs
    set w := if s ≤ 1 / 2 then aX else aY
    set e₀ := n s - (a • w + b • (c - G (AffineMap.lineMap vX vY s)))
    have hns : n s = a • w + b • (c - lam s) + e₀ := by simp only [e₀, lam]; abel
    have he₀' : ‖μ • e₀‖ ≤ μ * (κ / 2 * (a + b)) := by
      rw [norm_smul, Real.norm_of_nonneg hμ0.le]; exact mul_le_mul_of_nonneg_left he₀ hμ0.le
    have hκκ₀ : κ ≤ κ₀ := min_le_left _ _
    have hκκX : κ ≤ κX := (min_le_right _ _).trans (min_le_left _ _)
    have hκκY : κ ≤ κY := (min_le_right _ _).trans (min_le_right _ _)
    have hmM : m ≤ μ * κ / 2 * (a + b) := by
      simp only [m]
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ M * (a + b) := by
        rw [inv_le_iff_one_le_mul₀ hM] at hab1; rw [mul_comm]; exact hab1
      nlinarith [mul_pos hμ0 hκ]
    have hθ1 : μ * b ≤ 1 / 2 := by nlinarith
    rcases eq_or_lt_of_le ha with rfl | hapos
    · -- no `λ_F` component: clearance along `λ_G`
      refine ⟨lam s, μ * b, ⟨by positivity, by linarith⟩, μ • e₀, κ₀ * (μ * b), ?_, ?_, ?_⟩
      · show lam s + μ • n s = _
        rw [hns, zero_smul, zero_add]; module
      · have h1 : κ * (μ * b) ≤ κ₀ * (μ * b) :=
          mul_le_mul_of_nonneg_right hκκ₀ (mul_nonneg hμ0.le hb)
        have h2 : m ≤ μ * κ / 2 * (0 + b) := hmM
        rw [zero_add] at he₀' h2
        linarith
      · intro θ' hθ' y hy
        exact (mul_le_mul_of_nonneg_left hθ'.1 hκ₀.le).trans (hLC s hs θ' ⟨by
          linarith [hθ'.1, mul_nonneg hμ0.le hb], hθ'.2⟩ y hy)
    · have h1b : 0 < 1 - μ * b := by linarith
      set τ := μ * a / (1 - μ * b)
      have hτ0 : 0 ≤ τ := by positivity
      have hτle : τ ≤ μ * (2 * M) := by
        rw [div_le_iff₀ h1b]; nlinarith [mul_nonneg hμ0.le hb]
      have hτa : μ * a ≤ τ := by
        rw [le_div_iff₀ h1b]; nlinarith [mul_nonneg hμ0.le hb, mul_nonneg hμ0.le ha]
      have hkey : (1 - μ * b) * τ = μ * a := by simp only [τ]; field_simp
      rcases hend with h0 | hsX | hsY
      · exact absurd h0 hapos.ne'
      · -- near `X`
        have hs2 : s ≤ 1 / 2 := by linarith [hsX.trans (min_le_left _ _)]
        have hw : w = aX := ite_eq_left_iff.2 fun h => absurd hs2 h
        refine ⟨lam s + τ • aX, μ * b, ⟨by positivity, by linarith⟩, μ • e₀,
          κX * (μ * b + τ), ?_, ?_, ?_⟩
        · show lam s + μ • n s = _
          rw [hns, hw]
          have : μ • (a • aX) = ((1 - μ * b) * τ) • aX := by rw [hkey, smul_smul]
          rw [smul_add, smul_add, this]; module
        · have : κ * (μ * (a + b)) ≤ κX * (μ * b + τ) :=
            mul_le_mul hκκX (by linarith) (by positivity) hκX.le
          linarith
        · intro θ' hθ' y hy
          have := hwX s ⟨hs.1, hsX.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ τ
            ⟨hτ0, hτle.trans hμX⟩ θ' ⟨by linarith [hθ'.1, mul_nonneg hμ0.le hb], hθ'.2⟩ y hy
          rw [show vX + s • (vY - vX) = AffineMap.lineMap vX vY s from
            (lineMap_eq_add vX vY s).symm] at this
          exact (mul_le_mul_of_nonneg_left (show μ * b + τ ≤ θ' + τ by linarith [hθ'.1])
            hκX.le).trans this
      · -- near `Y`
        have hs2 : ¬ s ≤ 1 / 2 := by
          intro h; linarith [(min_le_left (1 / 4 : ℝ) (min σX σY))]
        have hw : w = aY := ite_eq_right_iff.2 fun h => absurd h hs2
        have hσ : 1 - s ∈ Icc (0 : ℝ) σY :=
          ⟨by linarith [hs.2], by linarith [(min_le_right _ _).trans (min_le_right σX σY) |>
            fun h => (show (min (1 / 4) (min σX σY)) ≤ σY from h)]⟩
        refine ⟨lam s + τ • aY, μ * b, ⟨by positivity, by linarith⟩, μ • e₀,
          κY * (μ * b + τ), ?_, ?_, ?_⟩
        · show lam s + μ • n s = _
          rw [hns, hw]
          have : μ • (a • aY) = ((1 - μ * b) * τ) • aY := by rw [hkey, smul_smul]
          rw [smul_add, smul_add, this]; module
        · have : κ * (μ * (a + b)) ≤ κY * (μ * b + τ) :=
            mul_le_mul hκκY (by linarith) (by positivity) hκY.le
          linarith
        · intro θ' hθ' y hy
          have := hwY (1 - s) hσ τ ⟨hτ0, hτle.trans hμY⟩ θ'
            ⟨by linarith [hθ'.1, mul_nonneg hμ0.le hb], hθ'.2⟩ y hy
          rw [show vY + (1 - s) • (vX - vY) = AffineMap.lineMap vX vY s from
            (lineMap_eq_add' vX vY s).symm] at this
          exact (mul_le_mul_of_nonneg_left (show μ * b + τ ≤ θ' + τ by linarith [hθ'.1])
            hκY.le).trans this)
  refine ⟨min δ₁ m, lt_min hδ₁ hm, ?_⟩
  rintro y ⟨p₀, hp₀, t, ht, rfl⟩ v hv
  rcases hp₀ with hp₀ | hp₀
  · exact (min_le_left _ _).trans (h₁ _ ⟨p₀, hp₀, t, ht, rfl⟩ v hv)
  · exact (min_le_right _ _).trans (h₂ _ ⟨p₀, hp₀, t, ht, rfl⟩ v hv)

end S5

end AdmissiblePrescribable
