module

public import AdmissiblePrescribable.PLTop.Surgery.TubeInj
public import AdmissiblePrescribable.PLTop.Surgery.DispSecant
public import AdmissiblePrescribable.PLTop.Surgery.ChartPush
public import AdmissiblePrescribable.PLTop.Surgery.CollarFamily

@[expose] public section

/-!
# The chart `Ξ` of C1♭: injective, and a collar

`Ξ(b, z) = G b + ε • Disp(π b, z)`, for base points `b` in a thin tube around the path `γ`
(within `η / 2` of `γ [0, 1]`), `z` in the unit box, and `ε` small. The input is the uniform
local structure of `exists_pushoff_margin`: each ball `B(γ s, η)` lies in a two-piece ball of `G`,
and the frames of the step frame at `π x`, `x ∈ B(γ s, η)`, have a uniform margin against the
interpolated linear parts.

* `chart_injective`: `Ξ` is injective on `B × box` (from `injective_thin_tube`);
* `chart_collar`: `G x + N z ∉ G(K)` for `x ∈ B`, a frame `N` at `π x` and `0 < ‖z‖ ≤ r₀`
  (from `Collar.collar_family`); hence `Ξ(b, z) ∉ G(K)` for `z ≠ 0` and `ε ≤ r₀`.

Non-degeneracy of `Ξ` on its pieces is a consequence of injectivity: an affine piece that is
injective on its cell extends to an affine map with injective linear part (source and target
have the same dimension). That is used for clause 3♭.
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace AdmissiblePrescribable

namespace Steps

variable {d p : ℕ} (S : Steps d p)

/-- The ramps are Lipschitz. -/
theorem abs_ramp_sub_le (k : Fin S.n) (hab : S.a k < S.b k) (s s' : ℝ) :
    |S.ramp k s - S.ramp k s'| ≤ |s - s'| / (S.b k - S.a k) := by
  have hd : 0 < S.b k - S.a k := sub_pos.2 hab
  unfold ramp
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [← sub_div, abs_div, abs_of_pos hd, sub_sub_sub_cancel_right]

/-- The displacement is Lipschitz in `s`. -/
theorem exists_disp_lip (hab : ∀ k, S.a k < S.b k) :
    ∃ L, 0 ≤ L ∧ ∀ s s' z, ‖S.disp s z - S.disp s' z‖ ≤ L * |s - s'| := by
  refine ⟨∑ k, ‖S.w k‖ / (S.b k - S.a k),
    Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (sub_pos.2 (hab k)).le,
    fun s s' z => (S.norm_disp_sub_le s s' z).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := S.abs_ramp_sub_le k (hab k) s s'
  calc |S.ramp k s - S.ramp k s'| * ‖S.w k‖ ≤ |s - s'| / (S.b k - S.a k) * ‖S.w k‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring

/-- The displacement is bounded on the unit box. -/
theorem exists_disp_le (hab : ∀ k, S.a k < S.b k) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ s z, (∀ i, |z i| ≤ 1) → ‖S.disp s z‖ ≤ C₀ := by
  obtain ⟨C, hC, hb⟩ := S.exists_bound
  refine ⟨C, hC, fun s z hz => ?_⟩
  obtain ⟨M, ⟨μ, hμ, -, -, rfl⟩, hM⟩ := S.disp_mem hab s hz
  rw [hM]
  refine (hb μ hμ z).trans ?_
  have : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs]; exact hz i
  nlinarith [norm_nonneg z]

/-- The frames are uniformly bounded in operator norm. -/
theorem exists_frames_opNorm_le :
    ∃ C, 0 ≤ C ∧ ∀ s, ∀ N ∈ S.frames s,
      ‖LinearMap.toContinuousLinearMap (Matrix.toLin' N)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := S.exists_bound
  refine ⟨C, hC, fun s N ⟨μ, hμ, _, _, hN⟩ => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
  rw [hN]
  simpa using hb μ hμ z

end Steps

variable {p q d : ℕ}

/-- The uniform local structure along `γ` (the output of `exists_pushoff_margin`). -/
def ChartLocal (G : (Fin q → ℝ) → Fin d → ℝ) (γ : ℝ → Fin q → ℝ) (π : (Fin q → ℝ) → ℝ)
    (S : Steps d p) (η C' : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c : Fin q → ℝ) (r : ℝ)
    (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
    ball (γ s) η ⊆ ball c r ∧
    (∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
    ∀ x ∈ ball (γ s) η, ∀ N ∈ S.frames (π x), ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
      ‖w‖ + ‖z‖ ≤ C' * ‖((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w + N *ᵥ z‖

/-- The frames as continuous linear maps. -/
def framesL (S : Steps d p) (s : ℝ) : Set ((Fin p → ℝ) →L[ℝ] (Fin d → ℝ)) :=
  (fun N : Matrix (Fin d) (Fin p) ℝ => LinearMap.toContinuousLinearMap (Matrix.toLin' N)) ''
    S.frames s

/-- **The chart is injective on a thin tube.** -/
theorem chart_injective {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} {S : Steps d p} {η C' : ℝ} (hη : 0 < η) (hC' : 0 ≤ C')
    (hloc : ChartLocal G γ π S η C') (hab : ∀ k, S.a k < S.b k)
    {Lπ : ℝ} (hπ : ∀ b b', |π b - π b'| ≤ Lπ * ‖b - b'‖)
    {B : Set (Fin q → ℝ)} (hB : IsCompact B) (hGc : ContinuousOn G B) (hinj : InjOn G B)
    (hBγ : ∀ b ∈ B, ∃ s ∈ Icc (0 : ℝ) 1, dist b (γ s) < η / 2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ b ∈ B, ∀ b' ∈ B, ∀ z z' : Fin p → ℝ, (∀ i, |z i| ≤ 1) →
      (∀ i, |z' i| ≤ 1) →
      G b + ε • S.disp (π b) z = G b' + ε • S.disp (π b') z' → b = b' ∧ z = z' := by
  obtain ⟨L, -, hL⟩ := S.exists_disp_lip hab
  obtain ⟨C₀, -, hC₀⟩ := S.exists_disp_le hab
  obtain ⟨ε₀, hε₀, hinjT⟩ := injective_thin_tube (box := {z : Fin p → ℝ | ∀ i, |z i| ≤ 1})
    (D := S.disp) (𝓜 := framesL S) hB hGc hinj hπ
    (fun s z hz z' hz' => by
      obtain ⟨N, hN, heq⟩ := S.exists_disp_sub hab s hz hz'
      exact ⟨_, ⟨N, hN, rfl⟩, by simpa using heq⟩)
    (fun s s' z _ => hL s s' z) (fun s z hz => hC₀ s z hz) (half_pos hη) hC'
    (fun b hb b' hb' hd => by
      obtain ⟨s, hs, hbs⟩ := hBγ b hb
      have hbB : b ∈ ball (γ s) η := mem_ball.2 (by linarith)
      have hb'B : b' ∈ ball (γ s) η := mem_ball.2 (by
        linarith [dist_triangle b' b (γ s), dist_comm b b'])
      obtain ⟨c, r, φ, A₁, A₂, hsub, htwo, hmar⟩ := hloc s hs
      obtain ⟨l, hl, hGd⟩ := Collar.sub_eq_of_two_piece htwo (hsub hbB) (hsub hb'B)
      refine ⟨LinearMap.toContinuousLinearMap (Collar.linMix A₁ A₂ l), hGd, ?_⟩
      rintro _ ⟨N, hN, rfl⟩ w z
      have := hmar b' hb'B N hN l hl z w
      rw [← linMat_linMix, LinearMap.toMatrix'_mulVec] at this
      simpa using this)
  exact ⟨ε₀, hε₀, fun ε hε b hb b' hb' z z' hz hz' heq => hinjT ε hε b hb b' hb' z hz z' hz' heq⟩

/-- **The collar of the chart.** -/
theorem chart_collar {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} {S : Steps d p} {η C' : ℝ} (hη : 0 < η)
    (hloc : ChartLocal G γ π S η C') {K : Set (Fin q → ℝ)} (hK : IsCompact K)
    (hGc : ContinuousOn G K) (hinj : InjOn G K) {B : Set (Fin q → ℝ)} (hB : IsCompact B)
    (hBK : B ⊆ K) (hBγ : ∀ b ∈ B, ∃ s ∈ Icc (0 : ℝ) 1, dist b (γ s) < η / 2) :
    ∃ r₀ > 0, ∀ x ∈ B, ∀ N ∈ S.frames (π x), ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
      ∀ v ∈ K, G v ≠ G x + N *ᵥ z := by
  obtain ⟨Cb, -, hCb⟩ := S.exists_frames_opNorm_le
  obtain ⟨r₀, hr₀, hcol⟩ := Collar.collar_family (Z := Fin p → ℝ) hK hGc hinj hB
    (γ := id) continuousOn_id hBK (𝓜 := fun x => framesL S (π x)) (C := Cb)
    (fun x _ M ⟨N, hN, hM⟩ => hM ▸ hCb _ N hN)
    (fun x₀ hx₀ => by
      obtain ⟨s, hs, hxs⟩ := hBγ x₀ hx₀
      obtain ⟨c, r, φ, A₁, A₂, hsub, htwo, hmar⟩ := hloc s hs
      refine ⟨η / 2, half_pos hη, φ, A₁, A₂, fun x hx => htwo x (hsub (mem_ball.2 ?_)), ?_⟩
      · have := mem_ball.1 hx
        simp only [id] at this
        linarith [dist_triangle x x₀ (γ s)]
      · have hev : ∀ᶠ x in 𝓝[B] x₀, x ∈ ball (γ s) η :=
          nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball.2 (by linarith)))
        filter_upwards [hev] with x hx
        rintro _ ⟨N, hN, rfl⟩ l hl z w hzw
        have hb := hmar x hx N hN l hl z w
        have e : ((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w + N *ᵥ z = 0 := by
          rw [← linMat_linMix, LinearMap.toMatrix'_mulVec, add_comm]
          simpa using hzw
        rw [e, norm_zero, mul_zero] at hb
        exact norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg w]) (norm_nonneg z)))
  refine ⟨r₀, hr₀, fun x hx N hN z hz hzr v hv => ?_⟩
  have := hcol x hx _ ⟨N, hN, rfl⟩ z hz hzr v hv
  simpa using this

/-- **The pushed chart misses `G(K)`.** For `0 < ε ≤ r₀` and `z ≠ 0` in the unit box,
`G x + ε • Disp(π x, z) ∉ G(K)`. -/
theorem chart_collar_disp {G : (Fin q → ℝ) → Fin d → ℝ} {γ : ℝ → Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ} {S : Steps d p} {η C' : ℝ} (hη : 0 < η)
    (hloc : ChartLocal G γ π S η C') (hab : ∀ k, S.a k < S.b k) {K : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hGc : ContinuousOn G K) (hinj : InjOn G K) {B : Set (Fin q → ℝ)}
    (hB : IsCompact B) (hBK : B ⊆ K)
    (hBγ : ∀ b ∈ B, ∃ s ∈ Icc (0 : ℝ) 1, dist b (γ s) < η / 2) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ε ∈ Ioc 0 r₀, ∀ x ∈ B, ∀ z : Fin p → ℝ, z ≠ 0 → (∀ i, |z i| ≤ 1) →
      ∀ v ∈ K, G v ≠ G x + ε • S.disp (π x) z := by
  obtain ⟨r₀, hr₀, hcol⟩ := chart_collar hη hloc hK hGc hinj hB hBK hBγ
  refine ⟨r₀, hr₀, fun ε hε x hx z hz hz1 v hv => ?_⟩
  obtain ⟨N, hN, hdisp⟩ := S.disp_mem hab (π x) hz1
  have hz1' : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs]; exact hz1 i
  rw [hdisp, ← mulVec_smul]
  refine hcol x hx N hN (ε • z) (smul_ne_zero hε.1.ne' hz) ?_ v hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
  nlinarith [hε.2, norm_nonneg z]

end AdmissiblePrescribable
