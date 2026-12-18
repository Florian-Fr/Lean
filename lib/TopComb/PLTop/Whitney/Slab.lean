module

public import TopComb.PLTop.Surgery.Chart
public import TopComb.PLTop.Whitney.WallBox
public import TopComb.PLTop.Whitney.RailPieces

@[expose] public section

/-!
# The slab along `G` for the injective Whitney move

The injective Whitney move (`PLTop/Whitney/InjStatement.lean`) moves the sheet `F` across `G`
inside the *slab* `Ψ(s, z) = G(γ s) + Nf s z` along the generic two-segment path `γ` of the
push-off (`exists_pushoff_margin`, `PLTop/Surgery/ChartPush.lean`). Here `Nf s` is the step frame
with the ramp weights, `Nf s = S.mix (ramp s)`: unlike the clamped displacement `S.disp s z` of
`whitneyCone`, it is linear in `z`, so that segments of the slab in the `z`-directions are slab
points again.

`exists_slab`: besides the path, the frame `Nf` is constant (`P₀`, `P₁`) near the ends, Lipschitz
and bounded; the slab misses `G(K)` for `0 < ‖z‖ ≤ r₀` (`chart_collar`); and near pairs on the
path have a secant `G(γ s') - G(γ s) = (s' - s) g` with a uniform margin
`|v| + ‖z‖ ≤ C ‖v g + Nf s' z‖` (the margin of the chart, `ChartLocal`).
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

variable {q : ℕ}

theorem apexPath_lo (a c b : Fin q → ℝ) {s : ℝ} (hs : s ≤ 1 / 2) :
    apexPath a c b s = a + (2 * s) • (c - a) := by
  rw [apexPath, ite_eq_left_iff.2 (fun h => absurd hs h), AffineMap.lineMap_apply_module']
  module

theorem apexPath_hi (a c b : Fin q → ℝ) {s : ℝ} (hs : 1 / 2 < s) :
    apexPath a c b s = b + (2 - 2 * s) • (c - b) := by
  rw [apexPath, ite_eq_right_iff.2 (fun h => absurd h (not_le.2 hs)), AffineMap.lineMap_apply_module']
  module

/-- **Secants of the two-segment path.** -/
theorem apexPath_sub (a c b : Fin q → ℝ) {s s' : ℝ} (hss : s ≤ s') :
    ∃ θ ∈ Icc (0 : ℝ) 1, apexPath a c b s' - apexPath a c b s =
      (s' - s) • (θ • ((2 : ℝ) • (c - a)) + (1 - θ) • ((2 : ℝ) • (b - c))) := by
  rcases le_or_gt s' (1 / 2) with h' | h'
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [apexPath_lo a c b h', apexPath_lo a c b (hss.trans h')]
    module
  rcases le_or_gt s (1 / 2) with h | h
  · have hlt : 0 < s' - s := by linarith
    refine ⟨(1 / 2 - s) / (s' - s), ⟨div_nonneg (by linarith) hlt.le,
      (div_le_one hlt).2 (by linarith)⟩, ?_⟩
    have e1 : (s' - s) * (1 - (1 / 2 - s) / (s' - s)) = s' - 1 / 2 := by
      field_simp; ring
    have e2 : (s' - s) * ((1 / 2 - s) / (s' - s)) = 1 / 2 - s := by field_simp
    rw [apexPath_hi a c b h', apexPath_lo a c b h, smul_add, smul_smul, smul_smul,
      smul_smul, e1, smul_smul, e2]
    module
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [apexPath_hi a c b h', apexPath_hi a c b h]
    module

/-- The secant directions of the two-segment path are close to `b - a`. -/
theorem norm_apexPath_dir_ge {a c b : Fin q → ℝ} (hc : ‖c - midpoint ℝ a b‖ ≤ ‖b - a‖ / 4)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖b - a‖ / 2 ≤ ‖θ • ((2 : ℝ) • (c - a)) + (1 - θ) • ((2 : ℝ) • (b - c))‖ := by
  have e : θ • ((2 : ℝ) • (c - a)) + (1 - θ) • ((2 : ℝ) • (b - c)) =
      (b - a) + ((2 * θ - 1) * 2) • (c - midpoint ℝ a b) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [e]
  have h1 : ‖((2 * θ - 1) * 2) • (c - midpoint ℝ a b)‖ ≤ 2 * ‖c - midpoint ℝ a b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have : |2 * θ - 1| ≤ 1 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    nlinarith [norm_nonneg (c - midpoint ℝ a b)]
  have h2 := norm_sub_norm_le (b - a) (-(((2 * θ - 1) * 2) • (c - midpoint ℝ a b)))
  rw [sub_neg_eq_add, norm_neg] at h2
  linarith

theorem norm_apexPath_dir_le (a c b : Fin q → ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖θ • ((2 : ℝ) • (c - a)) + (1 - θ) • ((2 : ℝ) • (b - c))‖ ≤
      2 * ‖c - a‖ + 2 * ‖b - c‖ := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1,
    abs_of_nonneg (sub_nonneg.2 hθ.2), abs_two]
  nlinarith [norm_nonneg (c - a), norm_nonneg (b - c), hθ.1, hθ.2]

end InjMove

namespace Steps

variable {d p : ℕ} (S : Steps d p)

/-- The step frame with the ramp weights at `s`. -/
def rmix (s : ℝ) : Matrix (Fin d) (Fin p) ℝ := S.mix fun k => S.ramp k s

theorem ramp_le_one (k : Fin S.n) (s : ℝ) : S.ramp k s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem rmix_mem_frames (hab : ∀ k, S.a k < S.b k) (s : ℝ) : S.rmix s ∈ S.frames s :=
  ⟨fun k => S.ramp k s, fun k => ⟨S.ramp_nonneg k s, S.ramp_le_one k s⟩,
    fun k hk => S.ramp_of_ge k (hab k) hk, fun k hk => S.ramp_of_le k (hab k) hk, rfl⟩

theorem rmix_of_le (hab : ∀ k, S.a k < S.b k) {s : ℝ} (hs : ∀ k, s ≤ S.a k) :
    S.rmix s = S.N₀ := by
  simp [rmix, mix, S.ramp_of_le _ (hab _) (hs _)]

theorem rmix_of_ge (hab : ∀ k, S.a k < S.b k) {s : ℝ} (hs : ∀ k, S.b k ≤ s) :
    S.rmix s = S.Nend := by
  simp [rmix, Nend, S.ramp_of_ge _ (hab _) (hs _)]

theorem norm_rmix_sub_le (hab : ∀ k, S.a k < S.b k) (s s' : ℝ) (z : Fin p → ℝ) :
    ‖S.rmix s *ᵥ z - S.rmix s' *ᵥ z‖ ≤
      (∑ k, ‖S.w k‖ / (S.b k - S.a k)) * |s - s'| * ‖z‖ := by
  rw [rmix, rmix, mix_mulVec, mix_mulVec, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul]
  have h1 := S.abs_ramp_sub_le k (hab k) s s'
  have h2 : |z (S.col k)| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z _
  have hd : 0 < S.b k - S.a k := sub_pos.2 (hab k)
  calc |S.ramp k s - S.ramp k s'| * |z (S.col k)| * ‖S.w k‖
      ≤ |s - s'| / (S.b k - S.a k) * ‖z‖ * ‖S.w k‖ := by gcongr
    _ = ‖S.w k‖ / (S.b k - S.a k) * |s - s'| * ‖z‖ := by ring

/-- The step frame with the ramp weights is affine in `s` off the corners of the ramps. -/
theorem affOff_rmix (hab : ∀ k, S.a k < S.b k) (z : Fin p → ℝ) (a b : ℝ) :
    InjMove.AffOff (fun s => S.rmix s *ᵥ z)
      (Finset.univ.image S.a ∪ Finset.univ.image S.b) a b := by
  have e : (fun s => S.rmix s *ᵥ z) =
      fun s => S.N₀ *ᵥ z + ∑ k, S.ramp k s • (z (S.col k) • S.w k) := by
    funext s
    simp only [rmix, mix_mulVec, smul_smul]
  rw [e]
  refine (InjMove.affOff_const _ _ a b).add (InjMove.AffOff.sum _ fun k _ => ?_)
  refine ((InjMove.affOff_clamp (hab k) a b).mono ?_).smul_const _
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp

end Steps

namespace InjMove

variable {p q d : ℕ}

/-- **The slab along `G`.** Under the hypotheses of `exists_pushoff_margin`, with the path apex
`c` within `‖b - a‖ / 4` of the midpoint: the frames `Nf s` are `P₀` near `s = 0` and `P₁` near
`s = 1`, Lipschitz and bounded; `G(γ s) + Nf s z ∉ G(K)` for `0 < ‖z‖ ≤ r₀`; and near pairs on
the path have a secant `(s' - s) g` with the margin `|v| + ‖z‖ ≤ C ‖v g + Nf s' z‖`. -/
theorem exists_slab (h : p + q = d) (hp : 0 < p) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U)
    (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {a b : Fin q → ℝ} (hab : a ≠ b) {ε : ℝ}
    (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x)
    {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ} (hP₀ : 0 < (blk h P₀ (linMat Aa)).det)
    (hP₁ : 0 < (blk h P₁ (linMat Ab)).det) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, ‖c - midpoint ℝ a b‖ ≤ ‖b - a‖ / 4 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
    ∃ Nf : ℝ → Matrix (Fin d) (Fin p) ℝ,
      (∃ s₀ > 0, (∀ s, s ≤ s₀ → Nf s = P₀) ∧ ∀ s, 1 - s₀ ≤ s → Nf s = P₁) ∧
      (∃ L, 0 ≤ L ∧ ∀ s s' z, ‖Nf s *ᵥ z - Nf s' *ᵥ z‖ ≤ L * |s - s'| * ‖z‖) ∧
      (∃ C, 0 ≤ C ∧ ∀ s z, ‖Nf s *ᵥ z‖ ≤ C * ‖z‖) ∧
      (∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
        ∀ v ∈ K, G v ≠ G (apexPath a c b s) + Nf s *ᵥ z) ∧
      (∃ ρS > 0, ∃ CS, 0 ≤ CS ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| < ρS →
        ∃ g : Fin d → ℝ, G (apexPath a c b s') - G (apexPath a c b s) = (s' - s) • g ∧
          ∀ (v : ℝ) (z : Fin p → ℝ), |v| + ‖z‖ ≤ CS * ‖v • g + Nf s' *ᵥ z‖) ∧
      (∃ Bn : Finset ℝ, ∀ (z : Fin p → ℝ) (a' b' : ℝ), AffOff (fun s => Nf s *ᵥ z) Bn a' b') := by
  have hba : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set ε' := min ε (‖b - a‖ / 4) with hε'def
  have hε' : 0 < ε' := lt_min hε (by positivity)
  obtain ⟨c, hc, hγU, hπγ, S, hS0, hS1, habS, -, η, hη, C', hC', hloc⟩ :=
    exists_pushoff_margin h hp hGpl hK hKc hinj hUo hUI hUK hab hε'
      (fun t ht w hw => hUε t ht (ball_subset_ball (min_le_left _ _) hw)) hρa hρb hAa hAb
      hP₀ hP₁
  have hab' : ∀ k, S.a k < S.b k := fun k => (habS k).2.1
  have hcm : ‖c - midpoint ℝ a b‖ ≤ ‖b - a‖ / 4 :=
    (le_of_lt (mem_ball_iff_norm.1 hc)).trans (min_le_right _ _)
  set γ := apexPath a c b with hγdef
  refine ⟨c, ball_subset_ball (min_le_left _ _) hc, hcm, hγU, S.rmix, ?_, ?_, ?_, ?_, ?_,
    ⟨_, fun z a' b' => S.affOff_rmix hab' z a' b'⟩⟩
  · -- the ends
    obtain ⟨s₀, hs₀, hs₀l⟩ := WallBox.exists_pos_lt_of_finset
      (Finset.univ.image fun k => min (S.a k) (1 - S.b k))
      (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
          forall_apply_eq_imp_iff]
        exact fun k => lt_min (habS k).1 (by linarith [(habS k).2.2]))
    have hk : ∀ k, s₀ < S.a k ∧ s₀ < 1 - S.b k := fun k => by
      have := hs₀l _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      exact ⟨this.trans_le (min_le_left _ _), this.trans_le (min_le_right _ _)⟩
    refine ⟨s₀, hs₀, fun s hs => ?_, fun s hs => ?_⟩
    · rw [S.rmix_of_le hab' fun k => hs.trans (hk k).1.le, hS0]
    · rw [S.rmix_of_ge hab' fun k => by linarith [(hk k).2], hS1]
  · exact ⟨_, Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (sub_pos.2 (hab' k)).le,
      S.norm_rmix_sub_le hab'⟩
  · obtain ⟨C, hC, hb⟩ := S.exists_bound
    exact ⟨C, hC, fun s z => hb _ (fun k => ⟨S.ramp_nonneg k s, S.ramp_le_one k s⟩) z⟩
  · -- the slab misses `G(K)`
    have hGc : ContinuousOn G K := hGpl.continuousOn.mono hKc
    have hBc : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image (continuous_apexPath a c b)
    obtain ⟨r₀, hr₀, hcol⟩ := chart_collar (π := pathParam a c b) hη hloc hK hGc hinj hBc
      (by rintro _ ⟨s, hs, rfl⟩; exact hUK (hγU s hs))
      (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [dist_self]; positivity⟩)
    refine ⟨r₀, hr₀, fun s hs z hz hzr v hv => ?_⟩
    have hN : S.rmix s ∈ S.frames (pathParam a c b (γ s)) := by
      rw [hπγ s hs]; exact S.rmix_mem_frames hab' s
    exact hcol _ ⟨s, hs, rfl⟩ _ hN z hz hzr v hv
  · -- the margin of near pairs
    set Lγ := 2 * ‖c - a‖ + 2 * ‖b - c‖ + 1 with hLγ
    have hLγ0 : 0 < Lγ := by positivity
    refine ⟨η / Lγ, div_pos hη hLγ0, max 1 (2 / ‖b - a‖) * C', by positivity,
      fun s hs s' hs' hss => ?_⟩
    -- the secant of the path
    obtain ⟨m, hm, hmlo, hmhi⟩ : ∃ m : Fin q → ℝ, γ s' - γ s = (s' - s) • m ∧
        ‖b - a‖ / 2 ≤ ‖m‖ ∧ ‖m‖ ≤ 2 * ‖c - a‖ + 2 * ‖b - c‖ := by
      rcases le_total s s' with h1 | h1
      · obtain ⟨θ, hθ, he⟩ := apexPath_sub a c b h1
        exact ⟨_, he, norm_apexPath_dir_ge hcm hθ, norm_apexPath_dir_le a c b hθ⟩
      · obtain ⟨θ, hθ, he⟩ := apexPath_sub a c b h1
        refine ⟨_, ?_, norm_apexPath_dir_ge hcm hθ, norm_apexPath_dir_le a c b hθ⟩
        rw [← neg_sub, he, ← neg_smul, neg_sub]
    have hγs' : γ s' ∈ ball (γ s) η := by
      rw [mem_ball, dist_eq_norm, hm, norm_smul, Real.norm_eq_abs]
      calc |s' - s| * ‖m‖ ≤ |s' - s| * Lγ := by gcongr; linarith
        _ < η / Lγ * Lγ := by
            gcongr; rw [abs_sub_comm]; exact hss
        _ = η := div_mul_cancel₀ _ hLγ0.ne'
    obtain ⟨c', r, φ, A₁, A₂, hsub, htwo, hmar⟩ := hloc s hs
    obtain ⟨l, hl, hGd⟩ := Collar.sub_eq_of_two_piece htwo (hsub (mem_ball_self hη))
      (hsub hγs')
    refine ⟨Collar.linMix A₁ A₂ l m, ?_, fun v z => ?_⟩
    · rw [hGd, hm, map_smul]
    have hN : S.rmix s' ∈ S.frames (pathParam a c b (γ s')) := by
      rw [hπγ s' hs']; exact S.rmix_mem_frames hab' s'
    have hb := hmar (γ s') hγs' _ hN l hl z (v • m)
    rw [← linMat_linMix, LinearMap.toMatrix'_mulVec, map_smul, norm_smul,
      Real.norm_eq_abs] at hb
    have hK1 : |v| ≤ max 1 (2 / ‖b - a‖) * (|v| * ‖m‖) := by
      have h2 : |v| * (‖b - a‖ / 2) ≤ |v| * ‖m‖ := by gcongr
      have h3 : |v| = 2 / ‖b - a‖ * (|v| * (‖b - a‖ / 2)) := by field_simp
      calc |v| = 2 / ‖b - a‖ * (|v| * (‖b - a‖ / 2)) := h3
        _ ≤ max 1 (2 / ‖b - a‖) * (|v| * ‖m‖) := by gcongr; exact le_max_right _ _
    have hK2 : ‖z‖ ≤ max 1 (2 / ‖b - a‖) * ‖z‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    calc |v| + ‖z‖ ≤ max 1 (2 / ‖b - a‖) * (|v| * ‖m‖ + ‖z‖) := by nlinarith
      _ ≤ max 1 (2 / ‖b - a‖) * (C' * ‖v • Collar.linMix A₁ A₂ l m + S.rmix s' *ᵥ z‖) := by
          gcongr
      _ = _ := by ring

end InjMove

end TopComb
