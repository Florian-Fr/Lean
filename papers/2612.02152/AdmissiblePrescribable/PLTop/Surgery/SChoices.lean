module

public import AdmissiblePrescribable.PLTop.Surgery.SPreSetup
public import AdmissiblePrescribable.PLTop.Whitney.Proof

@[expose] public section

/-!
# The instantiation, phase 1: the choices (C1♭)

`exists_pre`: from the hypotheses of C1♭ (`SurgeryCone`), the choices `SBox.Pre` before the apex
and `ε₁`:
* the end frames (`exists_end_frames`) and the affine radii;
* the `G`-side (`exists_gside`): the path, the fibre `Steps`, the tube and the chart facts at a
  scale `εc`;
* the twist (`Shear.exists_twist`) and the `G`-domain base, as families in `ε ≤ ε₀`;
* the scale `T`, the polygons (`exists_polygon`);
* the box facts.
-/

noncomputable section

open Set Metric Matrix Filter Topology

namespace AdmissiblePrescribable

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_fin {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ a > 0, ∀ i, a ≤ f i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun i => i.elim0⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- A choice function for a family `∀ ε ∈ Ioc 0 ε₀, ∃ x, P ε x`. -/
theorem exists_family {α : Type*} [Nonempty α] {ε₀ : ℝ} {Pr : ℝ → α → Prop}
    (h : ∀ ε ∈ Ioc 0 ε₀, ∃ x, Pr ε x) : ∃ f : ℝ → α, ∀ ε ∈ Ioc 0 ε₀, Pr ε (f ε) := by
  classical
  refine ⟨fun ε => if hε : ε ∈ Ioc 0 ε₀ then Classical.choose (h ε hε) else Classical.arbitrary α,
    fun ε hε => ?_⟩
  simp only [hε, ↓reduceDIte]
  exact Classical.choose_spec (h ε hε)

/-- An affine map that agrees with `F` near `u₀`, with `F u₀ = X`, gives `F (u₀ + v) = X + L v` on
a ball. -/
theorem exists_affine_ball {n d : ℕ} {F : (Fin n → ℝ) → Fin d → ℝ} {A : (Fin n → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    {u₀ : Fin n → ℝ} {X : Fin d → ℝ} (hA : ∀ᶠ u in 𝓝 u₀, F u = A u) (hX : F u₀ = X) :
    ∃ r > 0, ∀ v : Fin n → ℝ, ‖v‖ < r → F (u₀ + v) = X + A.linear v := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hA
  refine ⟨r, hr, fun v hv => ?_⟩
  have h1 : u₀ + v ∈ ball u₀ r := by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
  rw [hball _ h1, ← hX, hball _ (mem_ball_self hr)]
  have := A.map_vadd u₀ v
  rw [vadd_eq_add, vadd_eq_add] at this
  rw [add_comm u₀, this, add_comm]

theorem mul_lt_of_lt_div_mul {x y C a : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (ha : 0 < a)
    (h : x < y / (a * (C + 1))) : x * C < y / a := by
  rw [lt_div_iff₀ (by positivity)] at h
  rw [lt_div_iff₀ ha]
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Phase 1 of the instantiation: the choices.** -/
theorem exists_pre {d p q k : ℕ} (hpd : p + 2 ≤ d) (hqd : q + 2 ≤ d) (hpq : p + q = k + d)
    (hk : 0 < k) {h : (Fin d → ℝ) → ℝ} (hh : TauCeti.IsPiecewiseAffineOn h univ)
    {F : (Fin p → ℝ) → Fin d → ℝ} {G : (Fin q → ℝ) → Fin d → ℝ}
    (hF : TauCeti.IsPiecewiseAffineOn F (unitCube p)) (hFinj : InjOn F (unitCube p))
    (hG : TauCeti.IsPiecewiseAffineOn G (unitCube q))
    (hGinj : InjOn G {v | v ∈ unitCube q ∧ h (G v) ≤ 0})
    {X Y : Fin d → ℝ} {uX uY : Fin p → ℝ} {vX vY : Fin q → ℝ}
    (huX : uX ∈ interior (unitCube p)) (huY : uY ∈ interior (unitCube p))
    (hvX : vX ∈ interior (unitCube q)) (hvY : vY ∈ interior (unitCube q))
    (hFX : F uX = X) (hFY : F uY = Y) (hGX : G vX = X) (hGY : G vY = Y)
    {ρ : ℝ} {AFX AFY : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ} {AGX AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    (hρ : 0 < ρ) (hρXY : 2 * ρ < dist X Y)
    (hAFXi : Function.Injective AFX.linear) (hAFYi : Function.Injective AFY.linear)
    (hAGXi : Function.Injective AGX.linear) (hAGYi : Function.Injective AGY.linear)
    (hAFX : ∀ u ∈ unitCube p, dist (F u) X < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFX u')
    (hAFY : ∀ u ∈ unitCube p, dist (F u) Y < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFY u')
    (hAGX : ∀ v ∈ unitCube q, dist (G v) X < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGX v')
    (hAGY : ∀ v ∈ unitCube q, dist (G v) Y < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGY v')
    (hsupX : LinearMap.range AFX.linear ⊔ LinearMap.range AGX.linear = ⊤)
    (hsupY : LinearMap.range AFY.linear ⊔ LinearMap.range AGY.linear = ⊤)
    (htX : AFX.linear (uY - uX) ∉ LinearMap.range AGX.linear)
    (htY : AFY.linear (uY - uX) ∉ LinearMap.range AGY.linear)
    (hsX : AGX.linear (vY - vX) ∉ LinearMap.range AFX.linear)
    (hsY : AGY.linear (vY - vX) ∉ LinearMap.range AFY.linear)
    (Φ : ∀ {nN : ℕ}, (Fin q → ℝ) → Steps d (nN + 1) → Prop)
    (hO : GSideOracle (k := k) G vX vY Φ)
    {c : Fin d → ℝ}
    (hcone : coneOver c (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) ⊆ {z | h z < 0})
    (T₀ : ∀ {nN : ℕ}, (Fin q → ℝ) → Steps d (nN + 1) → ℝ)
    (hT₀ : ∀ {nN : ℕ} (cg : Fin q → ℝ) (S : Steps d (nN + 1)), 0 < T₀ cg S)
    {εg : ℝ} (hεg : 0 < εg) :
    ∃ P : SBox.Pre k (d - q - 1) q d p, Φ P.cg P.S ∧ P.T < T₀ P.cg P.S ∧
      dist P.cg (midpoint ℝ vX vY) < εg ∧ P.h = h ∧ P.F = F ∧ P.G = G ∧ P.uX = uX ∧
      P.e = uY - uX ∧ P.X = X ∧ P.Y = Y ∧ P.vX = vX ∧ P.vY = vY ∧ P.LFX = AFX.linear ∧
      P.LFY = AFY.linear ∧ P.LGX = AGX.linear ∧ P.LGY = AGY.linear := by
  -- dimensions
  set nN := d - q - 1 with hnN
  have hd : nN + 1 + q = d := by omega
  have hp : k + nN + 1 = p := by omega
  have hnN0 : 0 < nN := by omega
  obtain ⟨nG, hnG⟩ : ∃ nG, nG + 1 = q := ⟨q - 1, by omega⟩
  obtain ⟨rG, hkrG⟩ : ∃ rG, k + rG = nG := ⟨nG - k, by omega⟩
  have hrG : 0 < rG := by omega
  -- continuity and the Whitney circle
  have hhc : Continuous h := continuousOn_univ.1 hh.continuousOn
  have hFc : ContinuousOn F (unitCube p) := hF.continuousOn
  have hGc : ContinuousOn G (unitCube q) := hG.continuousOn
  have huXc : uX ∈ unitCube p := interior_subset huX
  have huYc : uY ∈ unitCube p := interior_subset huY
  have hvXc : vX ∈ unitCube q := interior_subset hvX
  have hvYc : vY ∈ unitCube q := interior_subset hvY
  set Λ : Set (Fin d → ℝ) := F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY with hΛdef
  have hhΛ : ∀ w ∈ Λ, h w < 0 := fun w hw => hcone (subset_coneOver c Λ hw)
  have hXY : X ≠ Y := fun hXY => by rw [hXY, dist_self] at hρXY; linarith
  set e : Fin p → ℝ := uY - uX with he_def
  -- `b_G`
  set bG : Set (Fin q → ℝ) := {v | v ∈ unitCube q ∧ h (G v) ≤ 0} with hbGdef
  have hbGc : bG ⊆ unitCube q := fun v hv => hv.1
  have hbG : IsCompact bG := by
    refine (isCompact_unitCube q).of_isClosed_subset ?_ hbGc
    exact (hhc.comp_continuousOn hGc).preimage_isClosed_of_isClosed
      (isCompact_unitCube q).isClosed isClosed_Iic
  -- the end frames
  obtain ⟨αX, βX, HX, hαXi, hβXi, hαβX, -, hboxX, hfibX⟩ :=
    exists_end_frames hpq hp rfl hd hk hnN0 AFX.linear AGX.linear hAFXi hAGXi hsupX htX
      (s := -1) (by norm_num)
  obtain ⟨αY, βY, HY, hαYi, hβYi, hαβY, -, hboxY, hfibY⟩ :=
    exists_end_frames hpq hp rfl hd hk hnN0 AFY.linear AGY.linear hAFYi hAGYi hsupY htY
      (s := 1) one_ne_zero
  -- the affine radii
  have hdX0 : dist (F uX) X < ρ := by rw [hFX, dist_self]; exact hρ
  have hdY0 : dist (F uY) Y < ρ := by rw [hFY, dist_self]; exact hρ
  have hdGX0 : dist (G vX) X < ρ := by rw [hGX, dist_self]; exact hρ
  have hdGY0 : dist (G vY) Y < ρ := by rw [hGY, dist_self]; exact hρ
  obtain ⟨ρX, hρX, hFXb⟩ := exists_affine_ball (hAFX uX huXc hdX0) hFX
  obtain ⟨ρY, hρY, hFYb⟩ := exists_affine_ball (hAFY uY huYc hdY0) hFY
  obtain ⟨σX, hσX, hGXb⟩ := exists_affine_ball (hAGX vX hvXc hdGX0) hGX
  obtain ⟨σY, hσY, hGYb⟩ := exists_affine_ball (hAGY vY hvYc hdGY0) hGY
  set CAX : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ) := ⟨AGX, AGX.continuous_of_finiteDimensional⟩
  set CAY : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ) := ⟨AGY, AGY.continuous_of_finiteDimensional⟩
  obtain ⟨σX', hσX', hσXG⟩ := Metric.eventually_nhds_iff_ball.1 (hAGX vX hvXc hdGX0)
  obtain ⟨σY', hσY', hσYG⟩ := Metric.eventually_nhds_iff_ball.1 (hAGY vY hvYc hdGY0)
  -- the tube around `[v_X, v_Y]` and the `G`-side
  set OG : Set (Fin q → ℝ) := interior (unitCube q) ∩ (fun v => h (G v)) ⁻¹' Iio 0 with hOGdef
  have hOG : IsOpen OG := ((hhc.comp_continuousOn hGc).mono interior_subset).isOpen_inter_preimage
    isOpen_interior isOpen_Iio
  have hsegOG : segment ℝ vX vY ⊆ OG := fun v hv =>
    ⟨(convex_unitCube q).interior.segment_subset hvX hvY hv, hhΛ _ (.inr ⟨v, hv, rfl⟩)⟩
  obtain ⟨θG₀, hθG₀, hθGO⟩ := exists_thick (isCompact_segment' vX vY) hOG hsegOG
  obtain ⟨θG, hθGdef⟩ : ∃ θG, θG = min θG₀ εg := ⟨_, rfl⟩
  have hθG : 0 < θG := by rw [hθGdef]; exact lt_min hθG₀ hεg
  have hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap vX vY t) θG ⊆ OG :=
    fun t ht w hw => hθGO w _ (lineMap_mem_segment' vX vY ht)
      ((mem_ball.1 hw).trans_le (by rw [hθGdef]; exact min_le_left _ _))
  have hOGI : OG ⊆ interior (unitCube q) := inter_subset_left
  have hOGb : OG ⊆ bG := fun v hv => ⟨interior_subset hv.1, le_of_lt hv.2⟩
  have hvXY : vX ≠ vY := fun hv => hXY (by rw [← hGX, ← hGY, hv])
  have hP₀ : 0 < (blk hd (LinearMap.toMatrix' AFX.linear * ncol (-1) e HX) (linMat CAX)).det :=
    hfibX
  have hP₁ : 0 < (blk hd (LinearMap.toMatrix' AFY.linear * ncol 1 e HY) (linMat CAY)).det :=
    hfibY
  have hβv : ∀ {L₁ : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ} {L₂ : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ}
      {α' : Matrix (Fin p) (Fin k) ℝ} {β' : Matrix (Fin q) (Fin k) ℝ},
      Function.Injective β'.mulVec → (∀ m, L₁ (α' *ᵥ m) = L₂ (β' *ᵥ m)) →
      L₂ (vY - vX) ∉ LinearMap.range L₁ →
      ∀ (z : Fin k → ℝ) (a : ℝ), β' *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0 := by
    intro L₁ L₂ α' β' hβi hαβ hs z a hz
    have h1 : L₁ (α' *ᵥ z) + a • L₂ (vY - vX) = 0 := by
      rw [hαβ, ← map_smul, ← map_add, hz, map_zero]
    have ha : a = 0 := by
      by_contra ha
      apply hs
      refine ⟨-a⁻¹ • (α' *ᵥ z), ?_⟩
      rw [map_smul, eq_neg_of_add_eq_zero_left h1, smul_neg, smul_smul, neg_mul,
        inv_mul_cancel₀ ha, neg_smul, one_smul, neg_neg]
    subst ha
    refine ⟨hβi (by simpa using hz), rfl⟩
  obtain ⟨cg, hcg, hγU, hπγ, S, hΦS, hS0, hS1, hab, ⟨η, hη, C', hC', hloc⟩, R₁, R₂, εG, hεG, KG,
      hKG, hΨG⟩ :=
    hO hnG hkrG hrG hd hG hbG hbGc hGinj hOG hOGI hOGb hvXY hθG hUε hσX' hσY'
      (AX := CAX) (AY := CAY) (fun x hx => hσXG x hx) (fun x hx => hσYG x hx) hβXi hβYi
      (hβv hβXi hαβX hsX) (hβv hβYi hαβY hsY) hP₀ hP₁
  set γ := apexPath vX cg vY with hγdef
  set π := pathParam vX cg vY with hπdef
  have hab' : ∀ i, S.a i < S.b i := fun i => (hab i).2.1
  -- the tube around the path
  have hγc : Continuous γ := continuous_apexPath _ _ _
  have hγK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image hγc
  have hγO : γ '' Icc 0 1 ⊆ OG := by rintro _ ⟨s, hs, rfl⟩; exact hγU s hs
  obtain ⟨θγ, hθγ, hθγO⟩ := exists_thick hγK hOG hγO
  set rT := min (θγ / 2) (η / 4) with hrTdef
  have hrT : 0 < rT := lt_min (by positivity) (by positivity)
  set BT : Set (Fin q → ℝ) := {b | ∃ s ∈ Icc (0 : ℝ) 1, dist b (γ s) ≤ rT} with hBTdef
  have hBTO : BT ⊆ OG := fun b ⟨s, hs, hds⟩ =>
    hθγO b _ ⟨s, hs, rfl⟩ (lt_of_le_of_lt hds (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  have hBT : IsCompact BT := by
    have : BT = (fun x : ℝ × (Fin q → ℝ) => γ x.1 + x.2) '' (Icc 0 1 ×ˢ closedBall 0 rT) := by
      ext b
      constructor
      · rintro ⟨s, hs, hds⟩
        exact ⟨(s, b - γ s), ⟨hs, by rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm]⟩,
          by simp⟩
      · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        refine ⟨s, hs, ?_⟩
        rwa [dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
    rw [this]
    exact (isCompact_Icc.prod (isCompact_closedBall 0 rT)).image (by fun_prop)
  have hBTb : BT ⊆ bG := hBTO.trans hOGb
  have hBTγ : ∀ b ∈ BT, ∃ s ∈ Icc (0 : ℝ) 1, dist b (γ s) < η / 2 := fun b ⟨s, hs, hds⟩ =>
    ⟨s, hs, lt_of_le_of_lt hds (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩
  -- the chart at scale `εc`
  obtain ⟨Lπ, hLπ, hπL⟩ := exists_pathParam_lip vX cg vY
  obtain ⟨ε₀i, hε₀i, hinjc⟩ := chart_injective hη hC' hloc hab' hπL hBT (hGc.mono
    (hBTb.trans hbGc)) (hGinj.mono hBTb) hBTγ
  obtain ⟨r₀c, hr₀c, hcolc⟩ := chart_collar_disp hη hloc hab' hbG (hGc.mono hbGc) hGinj hBT hBTb
    hBTγ
  -- the chart image stays in `{h < 0}`
  have hGBT : IsCompact (G '' BT) := hBT.image_of_continuousOn (hGc.mono (hBTb.trans hbGc))
  obtain ⟨rh, hrh, hrhO⟩ := exists_thick hGBT (isOpen_lt (hhc) continuous_const)
    (fun y ⟨b, hb, hby⟩ => by rw [← hby]; exact (hBTO hb).2)
  obtain ⟨CS, hCS0, hCS⟩ := S.exists_disp_bound hab'
  set εc := min (min ε₀i r₀c) (rh / (2 * (CS + 1))) with hεcdef
  have hεc : 0 < εc := lt_min (lt_min hε₀i hr₀c) (by positivity)
  have hcneg : ∀ b ∈ BT, ∀ z : Fin (nN + 1) → ℝ, (∀ i, |z i| ≤ 1) →
      h (G b + εc • S.disp (π b) z) < 0 := by
    intro b hb z hz
    refine hrhO _ (G b) ⟨b, hb, rfl⟩ ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hεc.le]
    have hz1 : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs]; exact hz i
    have h1 : ‖S.disp (π b) z‖ ≤ CS := (hCS _ z hz).trans (by nlinarith)
    have h2 : εc ≤ rh / (2 * (CS + 1)) := min_le_right _ _
    have h3 : εc * ‖S.disp (π b) z‖ ≤ rh / (2 * (CS + 1)) * CS :=
      mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    have h4 : rh / (2 * (CS + 1)) * CS < rh := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  -- the path parameter near the ends
  have hπ0 : π vX = 0 := by
    have := hπγ 0 (by norm_num); rwa [show γ 0 = vX from apexPath_zero _ _ _] at this
  have hπ1 : π vY = 1 := by
    have := hπγ 1 (by norm_num); rwa [show γ 1 = vY from apexPath_one _ _ _] at this
  obtain ⟨a₀, ha₀, ha₀le⟩ := exists_pos_le_fin S.a fun i => (hab i).1
  obtain ⟨b₀, hb₀, hb₀le⟩ := exists_pos_le_fin (fun i => 1 - S.b i) fun i => by
    linarith [(hab i).2.2]
  set σπ := min a₀ b₀ / (Lπ + 1) with hσπdef
  have hσπ : 0 < σπ := div_pos (lt_min ha₀ hb₀) (by linarith)
  have hLσ : Lπ * σπ < min a₀ b₀ := by
    have hm := lt_min ha₀ hb₀
    have : Lπ * σπ = min a₀ b₀ * (Lπ / (Lπ + 1)) := by rw [hσπdef]; field_simp
    rw [this]
    exact mul_lt_of_lt_one_right hm ((div_lt_one (by linarith)).2 (by linarith))
  -- the twist and the families
  have hp' : 0 < k + nN := by omega
  obtain ⟨εtw, hεtw, Ktw, hKtw, hΦ⟩ := Shear.exists_twist (h := hp) hp' hboxX hboxY
    (lo := 1 / 4) (hi := 3 / 4) (by norm_num)
  obtain ⟨Φf, hΦf⟩ := exists_family hΦ
  obtain ⟨ΨGf, hΨGf⟩ := exists_family hΨG
  -- the `F`-side open set
  set OF : Set (Fin p → ℝ) := interior (unitCube p) ∩ (fun u => h (F u)) ⁻¹' Iio 0
    with hOFdef
  have hOF : IsOpen OF := ((hhc.comp_continuousOn hFc).mono interior_subset).isOpen_inter_preimage
    isOpen_interior isOpen_Iio
  have hsegOF : segment ℝ uX uY ⊆ OF := fun u hu =>
    ⟨(convex_unitCube _).interior.segment_subset huX huY hu, hhΛ _ (.inl ⟨u, hu, rfl⟩)⟩
  obtain ⟨θF, hθF, hθFO⟩ := exists_thick (isCompact_segment' uX uY) hOF hsegOF
  -- the bounds
  set B := blk hp (catC rfl αX HX) (colOf e) with hBdef
  obtain ⟨CB, hCB, hCBb⟩ := exists_mulVec_bound B
  obtain ⟨CQ, hCQ, hCQb⟩ := exists_mulVec_bound (catC rfl αX HX)
  obtain ⟨CαX, hCαX, hCαXb⟩ := exists_mulVec_bound αX
  obtain ⟨CαY, hCαY, hCαYb⟩ := exists_mulVec_bound αY
  obtain ⟨CHX, hCHX, hCHXb⟩ := exists_mulVec_bound HX
  obtain ⟨CHY, hCHY, hCHYb⟩ := exists_mulVec_bound HY
  obtain ⟨CβX, hCβX, hCβXb⟩ := exists_mulVec_bound βX
  obtain ⟨CβY, hCβY, hCβYb⟩ := exists_mulVec_bound βY
  set Cα := CαX + CHX + CαY + CHY with hCαdef
  set Cβ := CβX + CβY with hCβdef
  have hCα : ∀ (m : Fin k → ℝ) (z : Fin nN → ℝ), ‖m‖ ≤ 1 → ‖z‖ ≤ 1 →
      ‖αX *ᵥ m + HX *ᵥ z‖ ≤ Cα ∧ ‖αY *ᵥ m + HY *ᵥ z‖ ≤ Cα := by
    intro m z hm hz
    have h1 := (hCαXb m).trans (mul_le_of_le_one_right hCαX hm)
    have h2 := (hCHXb z).trans (mul_le_of_le_one_right hCHX hz)
    have h3 := (hCαYb m).trans (mul_le_of_le_one_right hCαY hm)
    have h4 := (hCHYb z).trans (mul_le_of_le_one_right hCHY hz)
    exact ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
  have hCβ : ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ‖βX *ᵥ m‖ ≤ Cβ ∧ ‖βY *ᵥ m‖ ≤ Cβ := by
    intro m hm
    have h1 := (hCβXb m).trans (mul_le_of_le_one_right hCβX hm)
    have h2 := (hCβYb m).trans (mul_le_of_le_one_right hCβY hm)
    exact ⟨by linarith, by linarith⟩
  have hCα0 : 0 ≤ Cα := by positivity
  have hCβ0 : 0 ≤ Cβ := by positivity
  set ρF := min ρX ρY with hρFdef
  have hρF : 0 < ρF := lt_min hρX hρY
  set σG := min (min σX σY) σπ with hσGdef
  have hσG : 0 < σG := lt_min (lt_min hσX hσY) hσπ
  -- `T`
  obtain ⟨T, hT, hTl⟩ := exists_small [1 / 2, εc / 2, ρF / (2 * (‖e‖ + 1)),
    θF / (2 * (‖e‖ + 1)), T₀ cg S]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl) <;> first | positivity | exact hT₀ cg S)
  have hTT₀ : T < T₀ cg S := hTl _ (by simp)
  have hT1 : T < 1 / 2 := hTl _ (by simp)
  have hTεc : 2 * T ≤ εc := by have := hTl (εc / 2) (by simp); linarith
  have hTρ : T * ‖e‖ < ρF / 2 :=
    mul_lt_of_lt_div_mul hT.le (norm_nonneg e) two_pos (hTl _ (by simp))
  have hTθ : T * ‖e‖ < θF / 2 :=
    mul_lt_of_lt_div_mul hT.le (norm_nonneg e) two_pos (hTl _ (by simp))
  -- `ε₀`
  obtain ⟨ε₀, hε₀, hε₀l⟩ := exists_small [εtw, εG, εc, ρF / (2 * (Cα + 1)), σG / (Cβ + 1 + 1),
    rT / (KG + 1 + 1), θF / (2 * (CB * Ktw + CQ + 1))]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity)
  have hε₀tw : ε₀ < εtw := hε₀l _ (by simp)
  have hε₀G : ε₀ < εG := hε₀l _ (by simp)
  have hε₀c : ε₀ < εc := hε₀l _ (by simp)
  have hε₀α : ε₀ * Cα < ρF / 2 :=
    mul_lt_of_lt_div_mul hε₀.le hCα0 two_pos (hε₀l _ (by simp))
  have hε₀β : ε₀ * (Cβ + 1) < σG := by
    have := mul_lt_of_lt_div_mul hε₀.le (by linarith : (0 : ℝ) ≤ Cβ + 1) one_pos (y := σG)
      (by rw [one_mul]; exact hε₀l _ (by simp))
    rwa [div_one] at this
  have hε₀K : (KG + 1) * ε₀ ≤ rT := by
    have := mul_lt_of_lt_div_mul hε₀.le (by linarith : (0 : ℝ) ≤ KG + 1) one_pos (y := rT)
      (by rw [one_mul]; exact hε₀l _ (by simp))
    rw [div_one] at this; linarith
  have hε₀θ : ε₀ * (CB * Ktw + CQ) < θF / 2 :=
    mul_lt_of_lt_div_mul hε₀.le (by positivity) two_pos (hε₀l _ (by simp))
  have hεsub : ∀ ε ∈ Ioc (0 : ℝ) ε₀, ε ∈ Ioc 0 εtw := fun ε hε => ⟨hε.1, hε.2.trans hε₀tw.le⟩
  have hεsubG : ∀ ε ∈ Ioc (0 : ℝ) ε₀, ε ∈ Ioc 0 εG := fun ε hε => ⟨hε.1, hε.2.trans hε₀G.le⟩
  -- the box lies in `int I^p ∩ {h ∘ F < 0}`
  have hbox : ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ x ∈ SBox.Data.box (k := k) (nN := nN) (-T) (1 + T),
      SChart.fbox hp rfl uX B (Φf ε) ε x ∈ interior (unitCube p) ∧
        h (F (SChart.fbox hp rfl uX B (Φf ε) ε x)) < 0 := by
    rintro ε hε ⟨t, m, z⟩ ⟨ht, hm, hz⟩
    obtain ⟨-, -, hdisp, -, -, -⟩ := hΦf ε (hεsub ε hε)
    set w := SChart.pack hp rfl ε (t, m, z) with hw
    have hBw : B *ᵥ w = catC rfl αX HX *ᵥ (ε • catV rfl m z) + t • e :=
      Shear.blk_mulVec_ι hp _ _ _ _
    obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = max 0 (min t 1) := ⟨_, rfl⟩
    have hc₀ : c₀ ∈ Icc (0 : ℝ) 1 := by
      rw [hc₀def]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have htc : |t - c₀| ≤ T := by
      rw [abs_le]; constructor
      · rcases le_total t 0 with h0 | h0
        · rw [hc₀def, max_eq_left ((min_le_left _ _).trans h0)]; linarith [ht.1]
        · have : c₀ ≤ t := by rw [hc₀def]; exact max_le h0 (min_le_left _ _)
          linarith
      · rcases le_total t 1 with h1 | h1
        · have : t ≤ c₀ := by rw [hc₀def]; exact le_max_of_le_right (le_min le_rfl h1)
          linarith
        · rw [hc₀def, min_eq_right h1, max_eq_right zero_le_one]; linarith [ht.2]
    have hεz := SBox.Pre.smul_catV_norm hε.1 hm hz
    refine hθFO _ _ (lineMap_mem_segment' uX uY hc₀) ?_
    have heq : SChart.fbox hp rfl uX B (Φf ε) ε (t, m, z) - AffineMap.lineMap uX uY c₀ =
        B *ᵥ (Φf ε w - w) + catC rfl αX HX *ᵥ (ε • catV rfl m z) + (t - c₀) • e := by
      rw [SChart.fbox, mulVec_sub, ← hw, hBw, AffineMap.lineMap_apply_module', he_def]
      module
    rw [dist_eq_norm, heq]
    have h1 : ‖B *ᵥ (Φf ε w - w)‖ ≤ CB * (Ktw * ε) :=
      (hCBb _).trans (mul_le_mul_of_nonneg_left (hdisp w) hCB)
    have h2 : ‖catC rfl αX HX *ᵥ (ε • catV rfl m z)‖ ≤ CQ * ε :=
      (hCQb _).trans (mul_le_mul_of_nonneg_left hεz hCQ)
    have h3 : ‖(t - c₀) • e‖ ≤ T * ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right htc (norm_nonneg _)
    have h4 : ε * (CB * Ktw + CQ) ≤ ε₀ * (CB * Ktw + CQ) :=
      mul_le_mul_of_nonneg_right hε.2 (by positivity)
    calc ‖B *ᵥ (Φf ε w - w) + catC rfl αX HX *ᵥ (ε • catV rfl m z) + (t - c₀) • e‖
        ≤ CB * (Ktw * ε) + CQ * ε + T * ‖e‖ :=
          (norm_add₃_le).trans (add_le_add (add_le_add h1 h2) h3)
      _ = ε * (CB * Ktw + CQ) + T * ‖e‖ := by ring
      _ < θF := by linarith
  -- the polygons
  have hid : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => t) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ
  set αc : ℝ → Fin d → ℝ := fun r => F (uX + (T / 4 + r * (1 - 2 * (T / 4))) • e) with hαcdef
  set βc : ℝ → Fin d → ℝ := fun r =>
    G (γ r) + εc • S.disp r (Fin.cons (-(T / 4) / εc) 0) with hβcdef
  have hpar : ∀ r ∈ Icc (0 : ℝ) 1, T / 4 + r * (1 - 2 * (T / 4)) ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hαcPL : TauCeti.IsPiecewiseAffineOn αc (Icc 0 1) := by
    have hs : TauCeti.IsPiecewiseAffineOn (fun r : ℝ => T / 4 + r * (1 - 2 * (T / 4))) univ :=
      ((Box.pl_const_mul hid (1 - 2 * (T / 4))).add (TauCeti.isPiecewiseAffineOn_const (T / 4) _)).congr
        fun r _ => by ring
    have hl : TauCeti.IsPiecewiseAffineOn (fun r : ℝ => uX + (T / 4 + r * (1 - 2 * (T / 4))) • e)
        univ := (TauCeti.isPiecewiseAffineOn_vconst uX _).vadd (hs.smul_const e)
    refine hF.comp (hl.mono (subset_univ _)) fun r hr => ?_
    have := (convex_unitCube p).segment_subset huXc huYc
      (lineMap_mem_segment' uX uY (hpar r hr))
    rwa [AffineMap.lineMap_apply_module', ← he_def, add_comm] at this
  have hβcPL : TauCeti.IsPiecewiseAffineOn βc (Icc 0 1) := by
    have hg : TauCeti.IsPiecewiseAffineOn (fun r => G (γ r)) (Icc 0 1) :=
      hG.comp ((isPL_apexPath vX cg vY).mono (subset_univ _)) fun r hr =>
        interior_subset (hγU r hr).1
    have hd' : TauCeti.IsPiecewiseAffineOn
        (fun r : ℝ => εc • S.disp r (Fin.cons (-(T / 4) / εc) 0)) univ :=
      Box.pl_vsmul (S.isPL.comp (hid.prodMk (TauCeti.isPiecewiseAffineOn_vconst _ _))
        (mapsTo_univ _ _)) εc
    exact hg.vadd (hd'.mono (subset_univ _))
  obtain ⟨Na, ba, hNa, hba, hba0, hbaN, hpolyA⟩ := exists_polygon hαcPL
  obtain ⟨Nb, bb, hNb, hbb, hbb0, hbbN, hpolyB⟩ := exists_polygon hβcPL
  have hT4e : ‖(T / 4) • e‖ < ρF := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg e]
  have hT4e' : ‖(-(T / 4)) • e‖ < ρF := by rwa [neg_smul, norm_neg]
  have hT4c : |(T / 4) / εc| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hεc]; linarith
  have hPaB : αc (ba 0) = βc (bb 0) := by
    rw [hba0, hbb0]
    simp only [hαcdef, hβcdef, zero_mul, add_zero]
    rw [hFXb _ (lt_of_lt_of_le hT4e (min_le_left _ _)), show γ 0 = vX from apexPath_zero _ _ _,
      hGX, S.disp_of_le hab' (fun i => (hab i).1.le), hS0, ← mulVec_mulVec,
      SBox.Pre.ncol_cons, LinearMap.toMatrix'_mulVec, mulVec_zero, add_zero, map_smul, map_smul,
      smul_smul, show εc * (-1 * (-(T / 4) / εc)) = T / 4 by field_simp]
  have hPaN : αc (ba Na) = βc (bb Nb) := by
    rw [hbaN, hbbN]
    have hz1 : ∀ i, |(Fin.cons (-(T / 4) / εc) 0 : Fin (nN + 1) → ℝ) i| ≤ 1 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [neg_div, abs_neg] using hT4c
      · simp
    have hu : uX + (T / 4 + 1 * (1 - 2 * (T / 4))) • e = uY + (-(T / 4)) • e := by
      rw [he_def]; module
    simp only [hαcdef, hβcdef]
    rw [hu, hFYb _ (lt_of_lt_of_le hT4e' (min_le_right _ _)),
      show γ 1 = vY from apexPath_one _ _ _, hGY,
      S.disp_of_ge hab' (fun i => (hab i).2.2.le) hz1, hS1, ← mulVec_mulVec,
      SBox.Pre.ncol_cons, LinearMap.toMatrix'_mulVec, mulVec_zero, add_zero, map_smul, map_smul,
      smul_smul, show εc * (1 * (-(T / 4) / εc)) = -(T / 4) by field_simp]
  -- the path parameter near the ends
  have hπX : ∀ w : Fin q → ℝ, ‖w‖ < σG → ∀ i, π (vX + w) ≤ S.a i := by
    intro w hw i
    have h1 : |π (vX + w) - π vX| ≤ Lπ * ‖vX + w - vX‖ := hπL (vX + w) vX
    rw [hπ0, sub_zero, add_sub_cancel_left] at h1
    have h2 : Lπ * ‖w‖ ≤ Lπ * σπ :=
      mul_le_mul_of_nonneg_left (hw.le.trans (min_le_right _ _)) hLπ
    have h3 := (abs_le.1 h1).2
    linarith [min_le_left a₀ b₀, ha₀le i]
  have hπY : ∀ w : Fin q → ℝ, ‖w‖ < σG → ∀ i, S.b i ≤ π (vY + w) := by
    intro w hw i
    have h1 : |π (vY + w) - π vY| ≤ Lπ * ‖vY + w - vY‖ := hπL (vY + w) vY
    rw [hπ1, add_sub_cancel_left] at h1
    have h2 : Lπ * ‖w‖ ≤ Lπ * σπ :=
      mul_le_mul_of_nonneg_left (hw.le.trans (min_le_right _ _)) hLπ
    have h3 := (abs_le.1 h1).1
    linarith [min_le_right a₀ b₀, hb₀le i]
  have hσGX : σG ≤ σX := (min_le_left _ _).trans (min_le_left _ _)
  have hσGY : σG ≤ σY := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨
    { hp := hp
      hd := hd
      nG := nG
      rG := rG
      hnG := hnG
      hkrG := hkrG
      h := h
      F := F
      G := G
      hhpl := hh
      hFpl := hF
      hFinj := hFinj
      hGpl := hG
      hGinj := hGinj
      uX := uX
      e := e
      X := X
      Y := Y
      vX := vX
      vY := vY
      cg := cg
      LFX := AFX.linear
      LFY := AFY.linear
      LGX := AGX.linear
      LGY := AGY.linear
      αX := αX
      αY := αY
      βX := βX
      βY := βY
      HX := HX
      HY := HY
      hαβX := hαβX
      hαβY := hαβY
      hdetB := hboxX.ne'
      hdetBX := hboxX
      hdetBY := hboxY
      hfibX := hfibX
      hfibY := hfibY
      hLGXi := hAGXi
      hLGYi := hAGYi
      hLFXi := hAFXi
      hLFYi := hAFYi
      ρF := ρF
      σG := σG
      hFX := fun v hv => hFXb v (lt_of_lt_of_le hv (min_le_left _ _))
      hFY := fun v hv => by
        rw [show uX + e + v = uY + v by rw [he_def]; abel]
        exact hFYb v (lt_of_lt_of_le hv (min_le_right _ _))
      hGX := fun w hw => hGXb w (lt_of_lt_of_le hw hσGX)
      hGY := fun w hw => hGYb w (lt_of_lt_of_le hw hσGY)
      S := S
      hS0 := hS0
      hS1 := hS1
      hab := hab'
      hπX := hπX
      hπY := hπY
      hπγ := hπγ
      rT := rT
      htube := fun b hb => ⟨interior_subset (hBTO hb).1, (hBTO hb).2⟩
      εc := εc
      hεc := hεc
      hchart := fun b b' hb hb' z z' hz hz' heq =>
        hinjc εc ⟨hεc, (min_le_left _ _).trans (min_le_left _ _)⟩ b hb b' hb' z z' hz hz' heq
      hcollar := fun b hb z hz0 hz v hv hhv =>
        hcolc εc ⟨hεc, (min_le_left _ _).trans (min_le_right _ _)⟩ b hb z hz0 hz v ⟨hv, hhv⟩
      hcneg := hcneg
      ε₀ := ε₀
      hε₀ := hε₀
      Φ := Φf
      hΦpl := fun ε hε => (hΦf ε (hεsub ε hε)).1
      hΦbij := fun ε hε => (hΦf ε (hεsub ε hε)).2.1
      Ktw := Ktw
      hΦdisp := fun ε hε => (hΦf ε (hεsub ε hε)).2.2.1
      hΦlo := fun ε hε => (hΦf ε (hεsub ε hε)).2.2.2.1
      hΦcore := fun ε hε => (hΦf ε (hεsub ε hε)).2.2.2.2.1
      hΦhi := fun ε hε => (hΦf ε (hεsub ε hε)).2.2.2.2.2
      ΨG := ΨGf
      R₁ := R₁
      R₂ := R₂
      KG := KG
      hΨGinj := fun ε hε => (hΨGf ε (hεsubG ε hε)).2.1
      hΨGpl := fun ε hε => (hΨGf ε (hεsubG ε hε)).1
      hΨGcore := fun ε hε => (hΨGf ε (hεsubG ε hε)).2.2.1
      hΨGdist := fun ε hε => (hΨGf ε (hεsubG ε hε)).2.2.2.1
      hΨGlo := fun ε hε => (hΨGf ε (hεsubG ε hε)).2.2.2.2.1
      hΨGhi := fun ε hε => (hΨGf ε (hεsubG ε hε)).2.2.2.2.2
      T := T
      hT := hT
      hT1 := hT1
      hTεc := hTεc
      Cα := Cα
      hCα := hCα
      hρF := by linarith
      Cβ := Cβ
      hCβ := hCβ
      hσG := hε₀β
      hKG0 := hKG
      hKG := hε₀K
      hε₀c := hε₀c.le
      hbox := hbox
      i₀ := ⟨0, hk⟩
      Na := Na
      ba := ba
      Pa := fun i => αc (ba i)
      Nb := Nb
      bb := bb
      Pb := fun i => βc (bb i)
      hba := hba
      hba0 := hba0
      hbaN := hbaN
      hbb := hbb
      hbb0 := hbb0
      hbbN := hbbN
      hNa := hNa
      hNb := hNb
      hpolyA := hpolyA
      hpolyB := hpolyB
      hPaB := hPaB
      hPaN := hPaN },
    hΦS, hTT₀, (mem_ball.1 hcg).trans_le (by rw [hθGdef]; exact min_le_right _ _), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end AdmissiblePrescribable
