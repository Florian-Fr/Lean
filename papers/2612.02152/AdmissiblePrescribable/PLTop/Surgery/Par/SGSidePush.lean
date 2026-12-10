module

public import AdmissiblePrescribable.PLTop.Surgery.Par.SGSideStraight
public import AdmissiblePrescribable.PLTop.Surgery.Par.PushTrack
public import AdmissiblePrescribable.PLTop.Surgery.Par.PushSteps
public import AdmissiblePrescribable.PLTop.Surgery.Par.PushFold

@[expose] public section

/-!
# The `G`-side choices with the push (C1♭ for `q = d − 2`)

`exists_gside_straight_push`: `exists_gside_straight`, with fibre steps all of whose frames at `s`
have a first column `−x` with `x` good in the sense of `PushGood`: within `ε`, a positive
combination of the apex direction `c − λ_G(s)` and, within `s₁` of the ends, of `aX` (resp. `aY`).
The actual push `S.disp s (Fin.cons μ 0)` is `μ` times such a column.

* `loc_single`, `loc_mid`: the local data of the tracking chain at single-sheet points near the
  ends and at (N2) points, with the non-folding of the target (`PushFold`).
* The target is `t(s) = −(α(s) aX + β(s) aY + θ(s) (c − λ_G(s)))` with ramps `α`, `β` of width
  `s₁'`.
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace AdmissiblePrescribable

namespace Push

variable {q d n : ℕ}

theorem interp_mulVec (B₁ B₂ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (l : ℝ) (w : Fin q → ℝ) :
    ((1 - l) • LinearMap.toMatrix' B₁.linear + l • LinearMap.toMatrix' B₂.linear) *ᵥ w =
      (1 - l) • B₁.linear w + l • B₂.linear w := by
  simp [add_mulVec, smul_mulVec, LinearMap.toMatrix'_mulVec]

/-- **Local data at a single-sheet point.** -/
theorem loc_single {G : (Fin q → ℝ) → Fin d → ℝ} {K U : Set (Fin q → ℝ)} (hUo : IsOpen U)
    (hUK : U ⊆ K) (hinj : InjOn G K) {v v₀ : Fin q → ℝ} (hv : v ∈ U) {σ : ℝ}
    (hvA : v ∈ ball v₀ σ) {A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} (hA : ∀ x ∈ ball v₀ σ, G x = A x)
    {u : Fin d → ℝ} (hu : ∀ w, linMat A *ᵥ w ≠ u) :
    ∃ (c : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
      (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧ v ∈ ball c r ∧ ball c r ⊆ K ∧
        φ c = 0 ∧ (∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
        ∀ l ∈ Icc (0 : ℝ) 1,
          Function.Injective (consCol u ((1 - l) • linMat A₁ + l • linMat A₂)).mulVec := by
  obtain ⟨ρU, hρU, hU⟩ := Metric.isOpen_iff.1 hUo v hv
  have hσ : 0 < σ - dist v v₀ := sub_pos.2 (mem_ball.1 hvA)
  set r := min (σ - dist v v₀) ρU
  have hr : 0 < r := lt_min hσ hρU
  have hrA : ball v r ⊆ ball v₀ σ := fun x hx => by
    rw [mem_ball] at hx ⊢
    have := dist_triangle x v v₀
    have := min_le_left (σ - dist v v₀) ρU
    linarith
  have hrU : ball v r ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hU
  have htwo : ∀ x ∈ ball v r, ((ContinuousAffineMap.const ℝ (Fin q → ℝ) (0 : ℝ)) x ≤ 0 →
      G x = A x) ∧ (0 ≤ (ContinuousAffineMap.const ℝ (Fin q → ℝ) (0 : ℝ)) x → G x = A x) :=
    fun x hx => ⟨fun _ => hA x (hrA hx), fun _ => hA x (hrA hx)⟩
  refine ⟨v, r, ContinuousAffineMap.const ℝ _ 0, A, A, hr, mem_ball_self hr,
    hrU.trans hUK, rfl, htwo, fun l hl => ?_⟩
  have e : (1 - l) • linMat A + l • linMat A = linMat A := by
    rw [← add_smul, sub_add_cancel, one_smul]
  rw [e]
  refine inj_consCol (fun w w' hww => ?_) hu
  have e0 : (1 - (0 : ℝ)) • linMat A + (0 : ℝ) • linMat A = linMat A := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have h0 : ((1 - (0 : ℝ)) • linMat A + (0 : ℝ) • linMat A) *ᵥ (w - w') = 0 := by
    rw [e0, mulVec_sub, hww, sub_self]
  exact sub_eq_zero.1 (two_piece_inj hr htwo rfl ((hinj.mono hUK).mono hrU)
    ⟨le_rfl, zero_le_one⟩ h0)

/-- **Local data at an (N2) point**: the push `−(c − G v)` does not fold. -/
theorem loc_mid {G : (Fin q → ℝ) → Fin d → ℝ} {K U : Set (Fin q → ℝ)} (hUo : IsOpen U)
    (hUK : U ⊆ K) (hinj : InjOn G K) {v dir : Fin q → ℝ} (hv : v ∈ U)
    (hN2 : ∃ V ∈ 𝓝 v, ∃ (A₁ A₂ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ),
      φ.linear dir ≠ 0 ∧ φ v = 0 ∧ (∀ w ∈ V, 0 ≤ φ w → G w = A₁ w) ∧
        (∀ w ∈ V, φ w ≤ 0 → G w = A₂ w))
    {c : Fin d → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hH : ∀ τ, |τ| < τ₀ → ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ U,
      G (τ • dir + v) + ρ • (c - G (τ • dir + v)) ≠ G y) :
    ∃ (c' : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
      (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧ v ∈ ball c' r ∧ ball c' r ⊆ K ∧
        φ c' = 0 ∧ (∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
        ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective
          (consCol (-(c - G v)) ((1 - l) • linMat A₁ + l • linMat A₂)).mulVec := by
  obtain ⟨V, hV, A₁, A₂, φ, hdir, hφv, h1, h2⟩ := hN2
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨ρU, hρU, hU⟩ := Metric.isOpen_iff.1 hUo v hv
  set r := min r₀ ρU
  have hr : 0 < r := lt_min hr₀ hρU
  have hrV : ball v r ⊆ V := (ball_subset_ball (min_le_left _ _)).trans hr₀V
  have hrU : ball v r ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hU
  have htwo : ∀ x ∈ ball v r, (φ x ≤ 0 → G x = A₂ x) ∧ (0 ≤ φ x → G x = A₁ x) :=
    fun x hx => ⟨fun h => h2 x (hrV hx) h, fun h => h1 x (hrV hx) h⟩
  refine ⟨v, r, toCAff φ, toCAff A₂, toCAff A₁, hr, mem_ball_self hr, hrU.trans hUK, hφv,
    htwo, fun l hl => inj_consCol (fun w w' hww => ?_) fun w hw => ?_⟩
  · have h0 : ((1 - l) • linMat (toCAff A₂) + l • linMat (toCAff A₁)) *ᵥ (w - w') = 0 := by
      rw [mulVec_sub, hww, sub_self]
    exact sub_eq_zero.1 (two_piece_inj (φ := toCAff φ) hr htwo hφv ((hinj.mono hUK).mono hrU)
      hl h0)
  · have hw' : (1 - l) • A₂.linear (-w) + l • A₁.linear (-w) = c - G v := by
      have := interp_mulVec A₂ A₁ l w
      simp only [linMat, toCAff] at hw
      rw [map_neg, map_neg, smul_neg, smul_neg, ← neg_add, ← this]
      change -(((1 - l) • LinearMap.toMatrix' A₂.linear + l • LinearMap.toMatrix' A₁.linear) *ᵥ w)
        = c - G v
      rw [hw, neg_neg]
    exact not_mem_range_interp hr hφv hdir htwo hτ₀
      (fun τ hτ ρ hρ y hy => hH τ hτ ρ hρ y (hrU hy)) hl (-w) hw'

/-- The pointwise push target, the same predicate as `S5.PushGood` (`Par/S5Clear.lean`): `x` is, up
to a relative error `ε`, a positive combination of the apex direction `c − λ_G(s)` and, only within
`s₁` of the ends, of `aX` (resp. `aY`), with total weight in `[1/M, M]`. -/
def PushGood {q d : ℕ} (G : (Fin q → ℝ) → Fin d → ℝ) (vX vY : Fin q → ℝ) (c aX aY : Fin d → ℝ)
    (s₁ ε M s : ℝ) (x : Fin d → ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ M⁻¹ ≤ a + b ∧ a + b ≤ M ∧
    (a = 0 ∨ s ≤ s₁ ∨ 1 - s₁ ≤ s) ∧
    ‖x - (a • (if s ≤ 1 / 2 then aX else aY) + b • (c - G (AffineMap.lineMap vX vY s)))‖ ≤
      ε * (a + b)

end Push

/-- **The `G`-side choices along the straight segment, with the push** (C1♭, `q = d − 2`). -/
theorem exists_gside_straight_push {q d k r n nN : ℕ} (hn : n + 1 = q) (hkr : k + r = n)
    (hr : 0 < r) (hd : nN + 1 + q = d) (hnN : 0 < nN) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U)
    (hUK : U ⊆ K) {vX vY : Fin q → ℝ} (hXY : vX ≠ vY)
    {ε₀' : ℝ} (hε₀' : 0 < ε₀') (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap vX vY t) ε₀' ⊆ U)
    (hN2 : N2Along G vX vY)
    {AX AY : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {σX σY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (hAX : ∀ x ∈ ball vX σX, G x = AX x) (hAY : ∀ x ∈ ball vY σY, G x = AY x)
    {βX βY : Matrix (Fin q) (Fin k) ℝ}
    (hβX : ∀ (z : Fin k → ℝ) (a : ℝ), βX *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0)
    (hβY : ∀ (z : Fin k → ℝ) (a : ℝ), βY *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0)
    {P₀ P₁ : Matrix (Fin d) (Fin (nN + 1)) ℝ} (hP₀ : 0 < (blk hd P₀ (linMat AX)).det)
    (hP₁ : 0 < (blk hd P₁ (linMat AY)).det)
    -- the push data
    {c aX aY : Fin d → ℝ} (hP₀c : ∀ a, P₀ a 0 = -aX a) (hP₁c : ∀ a, P₁ a 0 = -aY a)
    (hHG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ U,
      G (AffineMap.lineMap vX vY s) + ρ • (c - G (AffineMap.lineMap vX vY s)) ≠ G y)
    (hHX : ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ U,
      (G vX + τ • aX) + ρ • (c - (G vX + τ • aX)) ≠ G y)
    (hHY : ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ U,
      (G vY + τ • aY) + ρ • (c - (G vY + τ • aY)) ≠ G y)
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U' : Set (Fin q → ℝ)), IsOpen U' → U'.Nonempty →
      U' ⊆ U → EqOn G A U' → c ∉ Set.range A)
    (hX : ∀ w, (AX : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear w ≠ aX)
    (hY : ∀ w, (AY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear w ≠ aY)
    {s₁ ε : ℝ} (hs₁ : 0 < s₁) (hε : 0 < ε) :
    ∃ cg ∈ ball (midpoint ℝ vX vY) ε₀',
      cg = midpoint ℝ vX vY ∧
      (∀ s ∈ Icc (0 : ℝ) 1, apexPath vX cg vY s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, pathParam vX cg vY (apexPath vX cg vY s) = s) ∧
      ∃ S : Steps d (nN + 1), S.N₀ = P₀ ∧ S.Nend = P₁ ∧
        (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
        (∃ η > 0, ∃ C', 0 ≤ C' ∧ ChartLocal G (apexPath vX cg vY) (pathParam vX cg vY) S η C') ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ A ∈ S.frames s,
          Push.PushGood G vX vY c aX aY s₁ ε 1 s (-Push.col0 A)) ∧
        ∃ R₁ R₂ : Matrix (Fin q) (Fin r) ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ KG : ℝ, 0 ≤ KG ∧
          ∀ ε' ∈ Ioc 0 ε₀, ∃ ΨG : (Fin q → ℝ) → Fin q → ℝ, TauCeti.IsPiecewiseAffineOn ΨG univ ∧
            Function.Injective ΨG ∧ (∀ s, ΨG (Shear.ι hn s 0) = apexPath vX cg vY s) ∧
            (∀ s z, ‖z‖ ≤ ε' → dist (ΨG (Shear.ι hn s z)) (apexPath vX cg vY s) ≤ KG * ε') ∧
            (∀ s z, s ≤ 1 / 4 → ‖z‖ ≤ ε' →
              ΨG (Shear.ι hn s z) = apexPath vX cg vY s + catC hkr βX R₁ *ᵥ z) ∧
            ∀ s z, 3 / 4 ≤ s → ‖z‖ ≤ ε' →
              ΨG (Shear.ι hn s z) = apexPath vX cg vY s + catC hkr βY R₂ *ᵥ z := by
  classical
  have h' : nN + (q + 1) = d := by omega
  set d₁ := vY - vX
  set γ : ℝ → Fin q → ℝ := fun s => AffineMap.lineMap vX vY s
  have hγc : Continuous γ := (AffineMap.lineMap vX vY : ℝ →ᵃ[ℝ] Fin q → ℝ).continuous_of_finiteDimensional
  have hγe : ∀ s, γ s = s • d₁ + vX := fun s => by
    simp only [γ, d₁, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := fun s hs => hUε s hs (mem_ball_self hε₀')
  have hGc : ContinuousOn G K := hGpl.continuousOn.mono hKc
  -- the ramp width
  set Ld := ‖d₁‖ + 1
  have hLd : 0 < Ld := by positivity
  set s' := min (min s₁ (1 / 8)) (min (σX / (4 * Ld)) (σY / (4 * Ld)))
  have hs'0 : 0 < s' := lt_min (lt_min hs₁ (by norm_num)) (lt_min (by positivity) (by positivity))
  have hs's₁ : s' ≤ s₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hs'8 : s' ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hs'X : s' ≤ σX / (4 * Ld) := (min_le_right _ _).trans (min_le_left _ _)
  have hs'Y : s' ≤ σY / (4 * Ld) := (min_le_right _ _).trans (min_le_right _ _)
  -- the target
  set pr : ℝ → ℝ := fun s => max 0 (min s 1)
  have hpr : Continuous pr := continuous_const.max (continuous_id.min continuous_const)
  have hprI : ∀ s, pr s ∈ Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hprs : ∀ s ∈ Icc (0 : ℝ) 1, pr s = s := fun s hs => by
    simp only [pr, min_eq_left hs.2, max_eq_right hs.1]
  set lam : ℝ → Fin d → ℝ := fun s => G (γ (pr s))
  have hlam : Continuous lam :=
    hGc.comp_continuous (hγc.comp hpr) fun s => hUK (hseg _ (hprI s))
  set α : ℝ → ℝ := fun s => max 0 (1 - s / s')
  set β : ℝ → ℝ := fun s => max 0 (1 - (1 - s) / s')
  set θ : ℝ → ℝ := fun s => 1 - α s - β s
  set t : ℝ → Fin d → ℝ := fun s => -(α s • aX + β s • aY + θ s • (c - lam s))
  have htc : Continuous t := by
    have hα : Continuous α := continuous_const.max (continuous_const.sub (continuous_id.div_const _))
    have hβ : Continuous β := continuous_const.max (continuous_const.sub
      ((continuous_const.sub continuous_id).div_const _))
    exact ((hα.smul continuous_const).add (hβ.smul continuous_const) |>.add
      (((continuous_const.sub hα).sub hβ).smul (continuous_const.sub hlam))).neg
  -- the ramps
  have hαle : ∀ s, 0 ≤ s → α s ≤ 1 := fun s hs =>
    max_le zero_le_one (by have := div_nonneg hs hs'0.le; linarith)
  have hβle : ∀ s, s ≤ 1 → β s ≤ 1 := fun s hs =>
    max_le zero_le_one (by have := div_nonneg (sub_nonneg.2 hs) hs'0.le; linarith)
  have hα0 : ∀ s, 0 ≤ α s := fun s => le_max_left _ _
  have hβ0 : ∀ s, 0 ≤ β s := fun s => le_max_left _ _
  have hαout : ∀ s, s' ≤ s → α s = 0 := fun s hs => max_eq_left (by
    have : 1 ≤ s / s' := by rw [le_div_iff₀ hs'0]; linarith
    linarith)
  have hβout : ∀ s, s ≤ 1 - s' → β s = 0 := fun s hs => max_eq_left (by
    have : 1 ≤ (1 - s) / s' := by rw [le_div_iff₀ hs'0]; linarith
    linarith)
  have hlam : ∀ s ∈ Icc (0 : ℝ) 1, lam s = G (γ s) := fun s hs => by simp only [lam, hprs s hs]
  -- the affine sheets at the ends
  have hAff : ∀ (A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)) (x y : Fin q → ℝ),
      A x = A y + (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear (x - y) := fun A x y => by
    have := (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear_apply_vsub x y
    simp only [vsub_eq_sub] at this
    rw [this]; simp
  have hvXU : vX ∈ U := by simpa [γ] using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hvYU : vY ∈ U := by simpa [γ] using hseg 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨ρX, hρX, hρXU⟩ := Metric.isOpen_iff.1 hUo vX hvXU
  obtain ⟨ρY, hρY, hρYU⟩ := Metric.isOpen_iff.1 hUo vY hvYU
  set rX := min σX ρX
  set rY := min σY ρY
  have hrX : 0 < rX := lt_min hσX hρX
  have hrY : 0 < rY := lt_min hσY hρY
  have hAX' : ∀ x ∈ ball vX rX, G x = (AX : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) x := fun x hx =>
    hAX x (ball_subset_ball (min_le_left _ _) hx)
  have hAY' : ∀ x ∈ ball vY rY, G x = (AY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) x := fun x hx =>
    hAY x (ball_subset_ball (min_le_left _ _) hx)
  have hrXU : ball vX rX ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hρXU
  have hrYU : ball vY rY ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hρYU
  have hBX : c ∉ Set.range (AX : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) :=
    hB _ _ isOpen_ball ⟨vX, mem_ball_self hrX⟩ hrXU hAX'
  have hBY : c ∉ Set.range (AY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) :=
    hB _ _ isOpen_ball ⟨vY, mem_ball_self hrY⟩ hrYU hAY'
  obtain ⟨τX, hτX, hHX'⟩ := hHX
  obtain ⟨τY, hτY, hHY'⟩ := hHY
  -- the local data along the path
  have hγX : ∀ s, 0 ≤ s → s ≤ 2 * s' → γ s ∈ ball vX σX := by
    intro s hs0 hs
    rw [mem_ball, dist_eq_norm, hγe, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs0]
    have h1 : s * ‖d₁‖ ≤ 2 * s' * Ld := by
      have := norm_nonneg d₁
      calc s * ‖d₁‖ ≤ 2 * s' * ‖d₁‖ := by gcongr
        _ ≤ 2 * s' * Ld := by gcongr; simp only [Ld]; linarith
    have h2 : 2 * s' * Ld ≤ σX / 2 := by
      have := mul_le_mul_of_nonneg_right hs'X (by positivity : (0 : ℝ) ≤ 2 * Ld)
      rw [show σX / (4 * Ld) * (2 * Ld) = σX / 2 by field_simp; ring] at this
      linarith
    linarith
  have hγY : ∀ s, s ≤ 1 → 1 - 2 * s' ≤ s → γ s ∈ ball vY σY := by
    intro s hs1 hs
    have e : γ s - vY = (s - 1) • d₁ := by rw [hγe]; simp only [d₁]; module
    rw [mem_ball, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have h1 : -(s - 1) * ‖d₁‖ ≤ 2 * s' * Ld := by
      have := norm_nonneg d₁
      calc -(s - 1) * ‖d₁‖ ≤ 2 * s' * ‖d₁‖ := by gcongr; linarith
        _ ≤ 2 * s' * Ld := by gcongr; simp only [Ld]; linarith
    have h2 : 2 * s' * Ld ≤ σY / 2 := by
      have := mul_le_mul_of_nonneg_right hs'Y (by positivity : (0 : ℝ) ≤ 2 * Ld)
      rw [show σY / (4 * Ld) * (2 * Ld) = σY / 2 by field_simp; ring] at this
      linarith
    linarith
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c' : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
      (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧ γ s ∈ ball c' r ∧ ball c' r ⊆ K ∧
        φ c' = 0 ∧ (∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
        ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective
          (Push.consCol (t s) ((1 - l) • linMat A₁ + l • linMat A₂)).mulVec := by
    intro s hs
    by_cases h1 : s ≤ 2 * s'
    · -- near `X`
      have hβs : β s = 0 := hβout s (by linarith)
      refine Push.loc_single hUo hUK hinj (hseg s hs) (hγX s hs.1 h1) hAX fun w hw => ?_
      have hw' : (AX : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear w = t s := by
        rw [← hw]; simp [linMat, LinearMap.toMatrix'_mulVec]
      have hGX : G vX = (AX : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) vX := hAX' vX (mem_ball_self hrX)
      have hls : lam s = G vX + (AX : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear (s • d₁) := by
        rw [hlam s hs, hAX (γ s) (hγX s hs.1 h1), hAff AX (γ s) vX, hγe, add_sub_cancel_right, hGX]
        rfl
      have hθs : θ s = 1 - α s := by simp only [θ, hβs, sub_zero]
      apply Push.not_mem_range_end (α := α s) (θ := θ s) hrX hAX' hBX hX hτX
        (fun τ hτ ρ hρ y hy => hHX' τ hτ ρ hρ y (hrXU hy)) (hα0 s) (by
          rw [hθs]; linarith [hαle s hs.1]) (by rw [hθs]; ring)
        ((θ s) • (s • d₁) - w)
      rw [map_sub, map_smul, hw']
      simp only [t, hls, hβs, zero_smul, add_zero]
      module
    by_cases h2 : 1 - 2 * s' ≤ s
    · -- near `Y`
      have hαs : α s = 0 := hαout s (by linarith)
      refine Push.loc_single hUo hUK hinj (hseg s hs) (hγY s hs.2 h2) hAY fun w hw => ?_
      have hw' : (AY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear w = t s := by
        rw [← hw]; simp [linMat, LinearMap.toMatrix'_mulVec]
      have hGY : G vY = (AY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) vY := hAY' vY (mem_ball_self hrY)
      have hls : lam s = G vY + (AY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear ((s - 1) • d₁) := by
        rw [hlam s hs, hAY (γ s) (hγY s hs.2 h2), hAff AY (γ s) vY, hGY]
        congr 2
        rw [hγe]; simp only [d₁]; module
      have hθs : θ s = 1 - β s := by simp only [θ, hαs, sub_zero]
      apply Push.not_mem_range_end (α := β s) (θ := θ s) hrY hAY' hBY hY hτY
        (fun τ hτ ρ hρ y hy => hHY' τ hτ ρ hρ y (hrYU hy)) (hβ0 s) (by
          rw [hθs]; linarith [hβle s hs.2]) (by rw [hθs]; ring)
        ((θ s) • ((s - 1) • d₁) - w)
      rw [map_sub, map_smul, hw']
      simp only [t, hls, hαs, zero_smul, zero_add]
      module
    · -- the middle
      push Not at h1 h2
      have hts : t s = -(c - G (γ s)) := by
        simp only [t, θ, hαout s (by linarith), hβout s (by linarith), hlam s hs]
        simp
      rw [hts]
      refine Push.loc_mid hUo hUK hinj (hseg s hs) (hN2 _ (lineMap_mem_segment hs)) hs'0
        fun τ hτ ρ hρ y hy => ?_
      have hτs : s + τ ∈ Icc (0 : ℝ) 1 := by
        rw [abs_lt] at hτ; constructor <;> linarith
      have e : τ • d₁ + γ s = γ (s + τ) := by rw [hγe, hγe]; module
      simp only [γ] at e
      rw [e]
      exact hHG (s + τ) hτs ρ hρ y hy
  -- the tracking chain and its steps
  have hP₀t : Push.col0 P₀ = t 0 := by
    ext a
    have hβ0' : β 0 = 0 := hβout 0 (by linarith)
    have hα0' : α 0 = 1 := by simp [α]
    simp [Push.col0, t, θ, hα0', hβ0', hP₀c]
  have hP₁t : Push.col0 P₁ = t 1 := by
    ext a
    have hα1 : α 1 = 0 := hαout 1 (by linarith)
    have hβ1 : β 1 = 1 := by simp [β]
    simp [Push.col0, t, θ, hα1, hβ1, hP₁c]
  obtain ⟨l, hl, htr⟩ := Push.exists_chainOK_track (h := hd) hnN h' hγc htc hloc
    (straight_dense hN2) hσX hσY (by simpa [γ] using hAX) (by simpa [γ] using hAY) hP₀ hP₁
    hP₀t hP₁t hε
  obtain ⟨S, hS0, hS1, hab, -, hmar, hdisp⟩ := Push.exists_steps_track hK hGc hinj
    hγc.continuousOn (fun s hs => hUK (hseg s hs)) hl htr
  obtain ⟨η, hη, C', hC', hloc'⟩ := hmar (segParam vX vY) (continuous_segParam vX vY)
    (fun s _ => segParam_lineMap hXY s)
  obtain ⟨R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩ :=
    GBase.exists_gbase_straight hn hkr hr hβX hβY (lo := 1 / 4) (hi := 3 / 4) (by norm_num)
  have hγm : apexPath vX (midpoint ℝ vX vY) vY = AffineMap.lineMap vX vY :=
    funext (apexPath_midpoint vX vY)
  have hπm : pathParam vX (midpoint ℝ vX vY) vY = segParam vX vY :=
    funext (pathParam_midpoint hXY)
  refine ⟨midpoint ℝ vX vY, mem_ball_self hε₀', rfl, ?_, ?_, S, hS0, hS1, hab, ⟨η, hη, C', hC', ?_⟩,
    ?_, R₁, R₂, ε₀, hε₀, KG, hKG, ?_⟩
  · rw [hγm]; exact hseg
  · rw [hγm, hπm]; exact fun s _ => segParam_lineMap hXY s
  · rw [hγm, hπm]; exact hloc'
  · -- the push target, for every frame
    intro s hs A hA
    have hd := hdisp s hs A hA
    have hnt : -Push.col0 A - (-(t s)) = -(Push.col0 A - t s) := by abel
    rcases le_or_gt s (1 / 2) with hs2 | hs2
    · have hβs : β s = 0 := hβout s (by linarith)
      refine ⟨α s, θ s, hα0 s, by simp only [θ, hβs]; linarith [hαle s hs.1],
        by simp [θ, hβs], by simp [θ, hβs], ?_, ?_⟩
      · rcases le_or_gt s s₁ with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (hαout s (by linarith))
      · have e : α s • (if s ≤ 1 / 2 then aX else aY) + θ s • (c - G (AffineMap.lineMap vX vY s))
            = -(t s) := by
          simp only [hs2, ite_true, t, hβs, zero_smul, add_zero, neg_neg, hlam s hs, γ]
        rw [e, hnt, norm_neg, show α s + θ s = 1 by simp only [θ, hβs]; ring, mul_one]
        exact hd
    · have hαs : α s = 0 := hαout s (by linarith)
      refine ⟨β s, θ s, hβ0 s, by simp only [θ, hαs]; linarith [hβle s hs.2],
        by simp [θ, hαs], by simp [θ, hαs], ?_, ?_⟩
      · rcases le_or_gt (1 - s₁) s with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl (hβout s (by linarith))
      · have e : β s • (if s ≤ 1 / 2 then aX else aY) + θ s • (c - G (AffineMap.lineMap vX vY s))
            = -(t s) := by
          simp only [not_le.2 hs2, ite_false, t, hαs, zero_smul, zero_add, neg_neg, hlam s hs, γ]
        rw [e, hnt, norm_neg, show β s + θ s = 1 by simp only [θ, hαs]; ring, mul_one]
        exact hd
  · rw [hγm]; exact hΨ


/-- Affine maps agreeing on a ball have the same linear part. -/
theorem linear_eq_of_eqOn_ball {q d : ℕ} {A B : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} {v : Fin q → ℝ}
    {r : ℝ} (hr : 0 < r) (hAB : ∀ x ∈ ball v r, A x = B x) : A.linear = B.linear := by
  refine LinearMap.ext fun w => ?_
  set t := r / (2 * (‖w‖ + 1))
  have ht : 0 < t := by positivity
  have hx : t • w + v ∈ ball v r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le]
    have : t * ‖w‖ ≤ t * (‖w‖ + 1) := by nlinarith
    have e : t * (‖w‖ + 1) = r / 2 := by simp only [t]; field_simp
    linarith
  have h1 := hAB _ hx
  have h0 := hAB v (mem_ball_self hr)
  rw [← vadd_eq_add, AffineMap.map_vadd, AffineMap.map_vadd, h0, vadd_eq_add, vadd_eq_add,
    map_smul, map_smul] at h1
  exact smul_right_injective _ ht.ne' (add_right_cancel h1)

/-- **The straight-path `G`-side oracle with the push** (C1♭, `q = d − 2`). The predicate:
the apex is the midpoint (the path is straight), and, when the end frames have first columns
`−aX`, `−aY`, every frame of the steps has a good push in the sense of `PushGood`. The hypotheses
are statement-level: (N2); the circle in `{h < 0}`; H′ on `λ_G` and on `λ_F` near `X`, `Y` against
`G(b_G)`; (B); transversality `aX ∉ range AGX`, `aY ∉ range AGY`. -/
theorem exists_gside_straight_oracle {q d k : ℕ} (hqd : q + 2 = d) {G : (Fin q → ℝ) → Fin d → ℝ}
    {vX vY : Fin q → ℝ} (hN2 : N2Along G vX vY) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, h (G (AffineMap.lineMap vX vY s)) < 0)
    {c aX aY : Fin d → ℝ}
    (hHG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ unitCube q, h (G y) ≤ 0 →
      G (AffineMap.lineMap vX vY s) + ρ • (c - G (AffineMap.lineMap vX vY s)) ≠ G y)
    (hHX : ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ unitCube q, h (G y) ≤ 0 →
      (G vX + τ • aX) + ρ • (c - (G vX + τ • aX)) ≠ G y)
    (hHY : ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ unitCube q, h (G y) ≤ 0 →
      (G vY + τ • aY) + ρ • (c - (G vY + τ • aY)) ≠ G y)
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U' : Set (Fin q → ℝ)), IsOpen U' → U'.Nonempty →
      U' ⊆ unitCube q → EqOn G A U' → c ∉ Set.range A)
    {AGX AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ} {ρG : ℝ} (hρG : 0 < ρG)
    (hGX : ∀ x ∈ ball vX ρG, G x = AGX x) (hGY : ∀ x ∈ ball vY ρG, G x = AGY x)
    (hXt : ∀ w, AGX.linear w ≠ aX) (hYt : ∀ w, AGY.linear w ≠ aY)
    {s₁ ε : ℝ} (hs₁ : 0 < s₁) (hε : 0 < ε) :
    GSideOracle (k := k) G vX vY (fun cg S => cg = midpoint ℝ vX vY ∧
      (Push.col0 S.N₀ = -aX → Push.col0 S.Nend = -aY → ∀ s ∈ Icc (0 : ℝ) 1, ∀ A ∈ S.frames s,
        Push.PushGood G vX vY c aX aY s₁ ε 1 s (-Push.col0 A))) := by
  intro r n nN hn hkr hr hd hGpl K U hK hKc hinj hUo hUI hUK hXY ε' hε' hUε AX AY σX σY hσX hσY
    hAX hAY βX βY _ _ hβX hβY P₀ P₁ hP₀ hP₁
  by_cases hc : Push.col0 P₀ = -aX ∧ Push.col0 P₁ = -aY
  · -- shrink `U` into `{h ∘ G < 0}`
    set U' := U ∩ (interior (unitCube q) ∩ (h ∘ G) ⁻¹' Iio 0)
    have hU'o : IsOpen U' := hUo.inter (((hh.comp_continuousOn hGpl.continuousOn).mono
      interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Iio)
    have hU'U : U' ⊆ U := inter_subset_left
    have hU'b : ∀ y ∈ U', y ∈ unitCube q ∧ h (G y) ≤ 0 := fun y hy =>
      ⟨interior_subset hy.2.1, (show h (G y) < 0 from hy.2.2).le⟩
    have hseg : AffineMap.lineMap vX vY '' Icc (0 : ℝ) 1 ⊆ U' := by
      rintro _ ⟨s, hs, rfl⟩
      have hU := hUε s hs (mem_ball_self hε')
      exact ⟨hU, hUI hU, hneg s hs⟩
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_Icc.image
      (AffineMap.lineMap vX vY : ℝ →ᵃ[ℝ] Fin q → ℝ).continuous_of_finiteDimensional
      ).exists_thickening_subset_open hU'o hseg
    have hUδ : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap vX vY t) δ ⊆ U' := fun t ht =>
      (Metric.ball_subset_thickening (mem_image_of_mem _ ht) δ).trans hδU
    have hnN : 0 < nN := by omega
    -- transversality for the oracle's end sheets
    have hlinX : (AX : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear = AGX.linear :=
      linear_eq_of_eqOn_ball (lt_min hσX hρG) fun x hx =>
        (hAX x (ball_subset_ball (min_le_left _ _) hx)).symm.trans
          (hGX x (ball_subset_ball (min_le_right _ _) hx))
    have hlinY : (AY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ).linear = AGY.linear :=
      linear_eq_of_eqOn_ball (lt_min hσY hρG) fun x hx =>
        (hAY x (ball_subset_ball (min_le_left _ _) hx)).symm.trans
          (hGY x (ball_subset_ball (min_le_right _ _) hx))
    obtain ⟨τX, hτX, hHX⟩ := hHX
    obtain ⟨τY, hτY, hHY⟩ := hHY
    obtain ⟨cg, -, hcg, hγU, hπγ, S, hS0, hS1, hab, hloc, hpush, R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩ :=
      exists_gside_straight_push hn hkr hr hd hnN hGpl hK hKc hinj hU'o (hU'U.trans hUK) hXY hδ
        hUδ hN2 hσX hσY hAX hAY hβX hβY hP₀ hP₁ (fun a => congrFun hc.1 a)
        (fun a => congrFun hc.2 a)
        (fun s hs ρ hρ y hy => hHG s hs ρ hρ y (hU'b y hy).1 (hU'b y hy).2)
        ⟨τX, hτX, fun τ hτ ρ hρ y hy => hHX τ hτ ρ hρ y (hU'b y hy).1 (hU'b y hy).2⟩
        ⟨τY, hτY, fun τ hτ ρ hρ y hy => hHY τ hτ ρ hρ y (hU'b y hy).1 (hU'b y hy).2⟩
        (fun A U'' ho hne hsub heq => hB A U'' ho hne (fun y hy => (hU'b y (hsub hy)).1) heq)
        (by rw [hlinX]; exact hXt) (by rw [hlinY]; exact hYt) hs₁ hε
    subst hcg
    exact ⟨midpoint ℝ vX vY, mem_ball_self hε', fun s hs => hU'U (hγU s hs), hπγ, S,
      ⟨rfl, fun _ _ => hpush⟩, hS0, hS1, hab, hloc, R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩
  · -- the push clause is vacuous
    obtain ⟨cg, -, hcg, hγU, hπγ, S, hS0, hS1, hab, hloc, R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩ :=
      exists_gside_straight hn hkr hr hd hGpl hK hKc hinj hUo hUK hXY hε' hUε hN2 hσX hσY hAX hAY
        hβX hβY hP₀ hP₁
    subst hcg
    refine ⟨midpoint ℝ vX vY, mem_ball_self hε', hγU, hπγ, S, ⟨rfl, fun h0 h1 => ?_⟩, hS0, hS1,
      hab, hloc, R₁, R₂, ε₀, hε₀, KG, hKG, hΨ⟩
    exact absurd ⟨hS0 ▸ h0, hS1 ▸ h1⟩ hc

end AdmissiblePrescribable
