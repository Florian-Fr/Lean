module

public import TopComb.TransformationGroups.SphereInvolutions.Flattening

/-!
# Straightening the end of a tube

Let `F : ℝⁿ × ℝ → Sⁿ × ℝ` be smooth, with injective differentials at the points of the axis `0 × ℝ`,
and let the height of `F(0, s)` have a positive derivative near `s = m`.

* `TopComb.exists_axis_straightening`: there is a map `D` that agrees with `F` below `m - 4δ`, has
  the same axis as `F` up to `m` and is a product `(v, s) ↦ (e(v), s + c)` above `m + δ`, with
  injective differentials along the axis.
* `TopComb.exists_first_crossing`: the choice of `m`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution

variable {n : ℕ}

/-! ### Real functions -/

/-- **The first passage at a high level.** A function that is the identity for small arguments and
exceeds `b` at `s₀` has a point `m ≤ s₀` above the level `b`, with positive derivative, which is
higher than all earlier points. -/
theorem exists_first_crossing {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) {a s₀ b : ℝ}
    (ha : ∀ s ≤ a, g s = s) (hb : b < g s₀) :
    ∃ m ≤ s₀, b < g m ∧ 0 < g' m ∧ ∀ s < m, g s < g m := by
  set r := min (min a s₀) (b - 1) with hr
  have hra : r ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hrs : r ≤ s₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hrb : r < b := (min_le_right _ _).trans_lt (sub_one_lt b)
  have hrs' : r < s₀ := hrs.lt_of_ne fun h => by
    have h1 := ha r hra
    rw [← h, h1] at hb
    exact hrb.not_gt hb
  set ε := min (1 / 2) ((g s₀ - b) / (2 * (s₀ - r))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num)
    (div_pos (sub_pos.2 hb) (mul_pos two_pos (sub_pos.2 hrs')))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε2 : ε * (s₀ - r) < g s₀ - b := by
    have h1 : ε * (2 * (s₀ - r)) ≤ g s₀ - b :=
      (le_div_iff₀ (mul_pos two_pos (sub_pos.2 hrs'))).1 (min_le_right _ _)
    nlinarith [mul_pos hε0 (sub_pos.2 hrs')]
  let f : ℝ → ℝ := fun s => g s - ε * s
  have hf : Continuous f := (continuous_iff_continuousAt.2 fun s => (hg s).continuousAt).sub
    (continuous_const.mul continuous_id)
  have hlow : ∀ s ≤ r, f s < f s₀ := fun s hs => by
    change g s - ε * s < g s₀ - ε * s₀
    rw [ha s (hs.trans hra)]
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.2 hε1.le)]
  obtain ⟨m, ⟨hm, hm'⟩, hmin⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const hf) :
    IsCompact (Icc r s₀ ∩ {s | f s₀ ≤ f s})).exists_isLeast ⟨s₀, ⟨hrs, le_rfl⟩, le_refl (f s₀)⟩
  have hlt : ∀ s < m, f s < f m := fun s hs => by
    refine lt_of_lt_of_le ?_ hm'
    rcases le_total s r with h | h
    · exact hlow s h
    · exact not_le.1 fun h1 => hs.not_ge (hmin ⟨⟨h, hs.le.trans hm.2⟩, h1⟩)
  refine ⟨m, hm.2, ?_, ?_, fun s hs => ?_⟩
  · have h1 : g s₀ - ε * s₀ ≤ g m - ε * m := hm'
    nlinarith [mul_le_mul_of_nonneg_left hm.1 hε0.le]
  · have h1 : HasDerivAt f (g' m - ε * 1) m := (hg m).sub ((hasDerivAt_id m).const_mul ε)
    have h2 : 0 ≤ g' m - ε * 1 := ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      self_notMem_Iio).1 (h1.hasDerivWithinAt (s := Iio m))) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.2 (hlt s hs).le) (sub_nonpos.2 (le_of_lt hs)))
    linarith
  · have h1 : g s - ε * s < g m - ε * m := hlt s hs
    nlinarith [mul_lt_mul_of_pos_left hs hε0]

/-- A smooth monotone function that is `0` below `p` and `1` above `q`. -/
def rise (p q s : ℝ) : ℝ := Real.smoothTransition ((s - p) / (q - p))

theorem contDiff_rise (p q : ℝ) : ContDiff ℝ ∞ (rise p q) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rise_of_le {p q s : ℝ} (h : p < q) (hs : s ≤ p) : rise p q s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) (sub_pos.2 h).le)

theorem rise_of_ge {p q s : ℝ} (h : p < q) (hs : q ≤ s) : rise p q s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h)).2 (sub_le_sub_right hs p))

theorem rise_nonneg (p q s : ℝ) : 0 ≤ rise p q s := Real.smoothTransition.nonneg _

theorem rise_le_one (p q s : ℝ) : rise p q s ≤ 1 := Real.smoothTransition.le_one _

theorem deriv_rise_nonneg {p q : ℝ} (h : p < q) (s : ℝ) : 0 ≤ deriv (rise p q) s :=
  (Real.smoothTransition.monotone.comp fun _ _ hs =>
    div_le_div_of_nonneg_right (sub_le_sub_right hs p) (sub_pos.2 h).le).deriv_nonneg

/-! ### The correction of the slope -/

/-- The derivative of a function on `ℝⁿ × ℝ` in the direction of `ℝⁿ`, at the points of the axis. -/
def axisSlope (h : Euc n × ℝ → ℝ) (s : ℝ) : Euc n →L[ℝ] ℝ :=
  (fderiv ℝ h (0, s)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)

theorem contDiff_fderiv_axis {h : Euc n × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ h (0, s) :=
  (hh.fderiv_right (by simp)).comp (contDiff_const.prodMk contDiff_id)

/-- **The correction of the slope along the axis.** -/
theorem exists_slope {h : Euc n × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {m δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ s ∈ Ioo (m - 5 * δ) (m + 3 * δ), 0 < fderiv ℝ h (0, s) (0, 1)) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ (fun s => κ s • axisSlope h s) ∧
      (∀ s ∉ Ioo (m - 4 * δ) (m + 2 * δ), κ s = 0) ∧
      (∀ s ∈ Icc (m - 3 * δ) (m + δ), κ s * fderiv ℝ h (0, s) (0, 1) = 1) ∧
      ∃ C, 0 ≤ C ∧ ∀ s, ‖κ s • axisSlope h s‖ ≤ C := by
  let β : ℝ → ℝ := fun s => rise (m - 4 * δ) (m - 3 * δ) s * (1 - rise (m + δ) (m + 2 * δ) s)
  have hβ : ContDiff ℝ ∞ β := (contDiff_rise _ _).mul (contDiff_const.sub (contDiff_rise _ _))
  have hβ0 : ∀ s ∉ Ioo (m - 4 * δ) (m + 2 * δ), β s = 0 := fun s hs => by
    rcases le_or_gt s (m - 4 * δ) with h1 | h1
    · simp only [β, rise_of_le (by linarith : m - 4 * δ < m - 3 * δ) h1, zero_mul]
    · have h2 : m + 2 * δ ≤ s := not_lt.1 fun h2 => hs ⟨h1, h2⟩
      simp only [β, rise_of_ge (by linarith : m + δ < m + 2 * δ) h2, sub_self, mul_zero]
  let κ : ℝ → ℝ := fun s => β s * (fderiv ℝ h (0, s) (0, 1))⁻¹
  have hκ0 : ∀ s ∉ Ioo (m - 4 * δ) (m + 2 * δ), κ s = 0 := fun s hs => by
    simp only [κ, hβ0 s hs, zero_mul]
  have h1 := contDiff_fderiv_axis hh
  have h2 : ContDiff ℝ ∞ (axisSlope h) := h1.clm_comp contDiff_const
  have hκ : ContDiff ℝ ∞ κ := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : s ∈ Ioo (m - 5 * δ) (m + 3 * δ)
    · exact hβ.contDiffAt.mul ((h1.clm_apply contDiff_const).contDiffAt.inv (hg s hs).ne')
    · have h3 : (Icc (m - 4 * δ) (m + 2 * δ))ᶜ ∈ 𝓝 s := isClosed_Icc.isOpen_compl.mem_nhds
        fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h3] with r hr using hκ0 r fun h => hr (Ioo_subset_Icc_self h)
  have h3 : ContDiff ℝ ∞ fun s => κ s • axisSlope h s := hκ.smul h2
  refine ⟨κ, h3, hκ0, fun s hs => ?_, ?_⟩
  · have h4 : β s = 1 := by
      simp only [β, rise_of_ge (by linarith : m - 4 * δ < m - 3 * δ) hs.1,
        rise_of_le (by linarith : m + δ < m + 2 * δ) hs.2, sub_zero, mul_one]
    change β s * _ * _ = 1
    rw [h4, one_mul, inv_mul_cancel₀ (hg s ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne']
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (m - 4 * δ) (m + 2 * δ))
      h3.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
    by_cases hs : s ∈ Ioo (m - 4 * δ) (m + 2 * δ)
    · exact (hC s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
    · rw [hκ0 s hs, zero_smul, norm_zero]
      exact le_max_right _ _

/-! ### Maps of `ℝⁿ × ℝ` -/

theorem contMDiff_iff_contDiff_prod {f : Euc n × ℝ → ℝ} :
    ContMDiff (modelQ n) 𝓘(ℝ, ℝ) ∞ f ↔ ContDiff ℝ ∞ f := by
  rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

theorem hasMFDerivAt_prod_iff {f : Euc n × ℝ → ℝ} {f' : Euc n × ℝ →L[ℝ] ℝ} {p : Euc n × ℝ} :
    HasMFDerivAt (modelQ n) 𝓘(ℝ, ℝ) f p f' ↔ HasFDerivAt f f' p := by
  refine Iff.trans ?_ hasMFDerivAt_iff_hasFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

theorem fderiv_axis_apply (L : Euc n × ℝ →L[ℝ] ℝ) (v : Euc n) (r : ℝ) :
    L (v, r) = L (v, 0) + r * L (0, 1) := by
  rw [show ((v, r) : Euc n × ℝ) = (v, 0) + r • (0, 1) by simp, map_add, map_smul, smul_eq_mul]

/-- The tube `F` with corrected slope. -/
def shearTube (F : Euc n × ℝ → USph n × ℝ) (κ : ℝ → ℝ) (p : Euc n × ℝ) : USph n × ℝ :=
  F (p.1, p.2 - κ p.2 * fderiv ℝ (fun q => (F q).2) (0, p.2) (p.1, 0))

/-- The tube `F` with a straight upper end. -/
def straightTube (F : Euc n × ℝ → USph n × ℝ) (κ φ γ ρ : ℝ → ℝ) (p : Euc n × ℝ) : USph n × ℝ :=
  ((shearTube F κ (p.1, φ p.2)).1,
    γ p.2 + (1 - ρ p.2) * ((shearTube F κ (p.1, φ p.2)).2 - (F (0, φ p.2)).2))

section Tube

variable {F : Euc n × ℝ → USph n × ℝ} {κ φ γ ρ : ℝ → ℝ}

theorem shearTube_axis (F : Euc n × ℝ → USph n × ℝ) (κ : ℝ → ℝ) (s : ℝ) :
    shearTube F κ (0, s) = F (0, s) := by
  simp only [shearTube, Prod.mk_zero_zero, map_zero, mul_zero, sub_zero]

theorem contDiff_height (hF : ContMDiff (modelQ n) (modelQ n) ∞ F) :
    ContDiff ℝ ∞ fun p => (F p).2 := contMDiff_iff_contDiff_prod.1 (contMDiff_snd.comp hF)

theorem contMDiff_shearTube (hF : ContMDiff (modelQ n) (modelQ n) ∞ F)
    (hκ : ContDiff ℝ ∞ fun s => κ s • axisSlope (fun p => (F p).2) s) :
    ContMDiff (modelQ n) (modelQ n) ∞ (shearTube F κ) :=
  hF.comp (contMDiff_fst.prodMk (contMDiff_iff_contDiff_prod.2
    (contDiff_snd.sub ((hκ.comp contDiff_snd).clm_apply contDiff_fst))))

theorem snd_mfderiv (hF : ContMDiff (modelQ n) (modelQ n) ∞ F) (p w : Euc n × ℝ) :
    (mfderiv (modelQ n) (modelQ n) F p w : Euc n × ℝ).2 = fderiv ℝ (fun p => (F p).2) p w := by
  have h1 := (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (F p)).comp p
    (hF.mdifferentiable (by simp) p).hasMFDerivAt
  exact congrArg (fun L : Euc n × ℝ →L[ℝ] ℝ => L w) (hasMFDerivAt_prod_iff.1 h1).fderiv.symm

/-- The differential of the tube with corrected slope. -/
theorem mfderiv_shearTube (hF : ContMDiff (modelQ n) (modelQ n) ∞ F)
    (hκ : ContDiff ℝ ∞ fun s => κ s • axisSlope (fun p => (F p).2) s) (s : ℝ) (v : Euc n) (r : ℝ) :
    (mfderiv (modelQ n) (modelQ n) (shearTube F κ) (0, s) (v, r) : Euc n × ℝ) =
      mfderiv (modelQ n) (modelQ n) F (0, s)
        (v, r - κ s * fderiv ℝ (fun p => (F p).2) (0, s) (v, 0)) := by
  let χ : Euc n × ℝ → Euc n × ℝ :=
    fun p => (p.1, p.2 - (κ p.2 • axisSlope (fun p => (F p).2) p.2) p.1)
  have h1 := ((hκ.differentiable (by simp) s).hasFDerivAt.comp ((0 : Euc n), s)
    hasFDerivAt_snd).clm_apply (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : Euc n), s)))
  have h2 := (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) ((0 : Euc n), s)).prodMk
    (hasMFDerivAt_prod_iff.2 (hasFDerivAt_snd.sub h1))
  have h3 : χ (0, s) = (0, s) := by simp [χ]
  have h4 := (hF.mdifferentiable (by simp) (χ (0, s))).hasMFDerivAt.comp ((0 : Euc n), s) h2
  refine (congrArg (fun L : Euc n × ℝ →L[ℝ] Euc n × ℝ => L (v, r)) h4.mfderiv).trans ?_
  have h5 : ∀ p : Euc n × ℝ, p = (0, s) → ∀ w w' : Euc n × ℝ, w = w' →
      (mfderiv (modelQ n) (modelQ n) F p w : Euc n × ℝ) =
        mfderiv (modelQ n) (modelQ n) F (0, s) w' := by
    rintro _ rfl _ _ rfl
    rfl
  refine h5 _ h3 _ _ (Prod.ext rfl ?_)
  change r - (κ s * fderiv ℝ (fun p => (F p).2) (0, s) (v, 0) +
    fderiv ℝ (fun s => κ s • axisSlope (fun p => (F p).2) s) s r 0) = _
  rw [map_zero, add_zero]

/-- **Differentials of a straightened tube** along the axis. -/
theorem injective_mfderiv_straightTube (hF : ContMDiff (modelQ n) (modelQ n) ∞ F)
    (hκ : ContDiff ℝ ∞ fun s => κ s • axisSlope (fun p => (F p).2) s) {s γ' φ' ρ' : ℝ}
    (hi : Function.Injective (mfderiv (modelQ n) (modelQ n) F (0, φ s)))
    (hκs : κ (φ s) * fderiv ℝ (fun p => (F p).2) (0, φ s) (0, 1) = 1)
    (hφ : HasDerivAt φ φ' s) (hγ : HasDerivAt γ γ' s) (hρ : HasDerivAt ρ ρ' s) (h0 : 0 < γ') :
    Function.Injective (mfderiv (modelQ n) (modelQ n) (straightTube F κ φ γ ρ) (0, s)) := by
  set h : Euc n × ℝ → ℝ := fun p => (F p).2 with hh
  have hF₁ := contMDiff_shearTube hF hκ
  set g' := fderiv ℝ h (0, φ s) (0, 1) with hg'
  have hsnd : ∀ (v : Euc n) (r : ℝ), (mfderiv (modelQ n) (modelQ n) (shearTube F κ)
      (0, φ s) (v, r) : Euc n × ℝ).2 = r * g' := fun v r => by
    rw [mfderiv_shearTube hF hκ]
    refine (snd_mfderiv hF _ _).trans ?_
    rw [fderiv_axis_apply]
    linear_combination (-fderiv ℝ h (0, φ s) (v, 0)) * hκs
  have hω : HasFDerivAt (fun p : Euc n × ℝ => φ p.2) (φ' • ContinuousLinearMap.snd ℝ (Euc n) ℝ)
      (0, s) := hφ.comp_hasFDerivAt ((0 : Euc n), s) hasFDerivAt_snd
  have hω' := (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) ((0 : Euc n), s)).prodMk
    (hasMFDerivAt_prod_iff.2 hω)
  have h1 := (hF₁.mdifferentiable (by simp) (0, φ s)).hasMFDerivAt.comp ((0 : Euc n), s) hω'
  have h2 := (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) _).comp ((0 : Euc n), s) h1
  have h3 := hasMFDerivAt_prod_iff.1 ((hasMFDerivAt_snd (I := 𝓡 n)
    (I' := 𝓘(ℝ, ℝ)) _).comp ((0 : Euc n), s) h1)
  have h4 : HasFDerivAt (fun p : Euc n × ℝ => h (0, φ p.2))
      (g' • φ' • ContinuousLinearMap.snd ℝ (Euc n) ℝ) (0, s) := by
    have h5 : HasDerivAt (fun r : ℝ => h (0, r)) g' (φ s) :=
      ((contDiff_height hF).differentiable (by simp) (0, φ s)).hasFDerivAt.comp_hasDerivAt (φ s)
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    exact h5.comp_hasFDerivAt ((0 : Euc n), s) hω
  have h5 : HasFDerivAt (fun p : Euc n × ℝ => (shearTube F κ (p.1, φ p.2)).2 - h (0, φ p.2))
      (0 : Euc n × ℝ →L[ℝ] ℝ) (0, s) := by
    refine (h3.sub h4).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    refine (congrArg (· - g' * (φ' * w.2)) (hsnd w.1 (φ' * w.2))).trans ?_
    change φ' * w.2 * g' - g' * (φ' * w.2) = 0
    ring
  have h6 : HasFDerivAt (fun p : Euc n × ℝ => (straightTube F κ φ γ ρ p).2)
      (γ' • ContinuousLinearMap.snd ℝ (Euc n) ℝ) (0, s) := by
    refine ((hγ.comp_hasFDerivAt ((0 : Euc n), s) hasFDerivAt_snd).add
      (((hρ.const_sub 1).comp_hasFDerivAt (f := Prod.snd) ((0 : Euc n), s)
        hasFDerivAt_snd).mul h5)).congr_fderiv ?_
    rw [show (shearTube F κ (((0 : Euc n), s).1, φ ((0 : Euc n), s).2)).2 -
      h (0, φ ((0 : Euc n), s).2) = 0 from sub_eq_zero.2 (congrArg Prod.snd (shearTube_axis F κ _))]
    simp
  have h7 := (h2.prodMk (hasMFDerivAt_prod_iff.2 h6)).mfderiv
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h8 : (((mfderiv (modelQ n) (modelQ n) (shearTube F κ) (0, φ s) (w.1, φ' * w.2) :
      Euc n × ℝ).1, γ' * w.2) : Euc n × ℝ) = 0 :=
    (congrArg (fun L : Euc n × ℝ →L[ℝ] Euc n × ℝ => L w) h7).symm.trans hw
  have h9 : γ' * w.2 = 0 := congrArg Prod.snd h8
  have h10 : w.2 = 0 := (mul_eq_zero.1 h9).resolve_left h0.ne'
  have h11 : ∀ z : Euc n × ℝ, z.1 = 0 → z.2 = 0 → z = 0 := fun z h h' => Prod.ext h h'
  have h12 : (mfderiv (modelQ n) (modelQ n) (shearTube F κ) (0, φ s) (w.1, φ' * w.2) :
      Euc n × ℝ) = 0 := h11 _ (congrArg (fun p : Euc n × ℝ => p.1) h8)
    ((hsnd w.1 (φ' * w.2)).trans (by rw [h10, mul_zero, zero_mul]))
  have h13 := hi (((mfderiv_shearTube hF hκ _ _ _).symm.trans h12).trans (map_zero _).symm)
  have h14 := congrArg (fun p : Euc n × ℝ => p.1) h13
  exact Prod.ext h14 h10

end Tube

/-- **Straightening the end of a tube.** -/
theorem exists_axis_straightening {F : Euc n × ℝ → USph n × ℝ}
    (hF : ContMDiff (modelQ n) (modelQ n) ∞ F)
    (hi : ∀ s, Function.Injective (mfderiv (modelQ n) (modelQ n) F (0, s))) {m δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ s ∈ Ioo (m - 5 * δ) (m + 3 * δ), 0 < fderiv ℝ (fun p => (F p).2) (0, s) (0, 1)) :
    ∃ (κ φ γ ρ : ℝ → ℝ) (c C : ℝ), Continuous (shearTube F κ) ∧
      ContMDiff (modelQ n) (modelQ n) ∞ (straightTube F κ φ γ ρ) ∧
      (∀ s, IsLocalDiffeomorphAt (modelQ n) (modelQ n) ∞ (straightTube F κ φ γ ρ) (0, s)) ∧
      0 ≤ C ∧ (∀ s v, |κ s * fderiv ℝ (fun p => (F p).2) (0, s) (v, 0)| ≤ C * ‖v‖) ∧
      (∀ s ∉ Ioo (m - 4 * δ) (m + 2 * δ), κ s = 0) ∧
      (∀ s, ρ s ∈ Icc 0 1) ∧ (∀ s ≤ m - 2 * δ, ρ s = 0) ∧ (∀ s, m ≤ s → ρ s = 1) ∧
      (∀ s ≤ m, φ s = s ∧ γ s = (F (0, s)).2) ∧ (∀ s, m ≤ s → φ s ∈ Icc m (m + δ)) ∧
      (∀ s, m + δ ≤ s → φ s = m ∧ γ s = s + c) ∧ StrictMonoOn γ (Ici m) := by
  have hh := contDiff_height hF
  set h : Euc n × ℝ → ℝ := fun p => (F p).2 with hh'
  obtain ⟨κ, hκ, hκ0, hκ1, C, hC0, hC⟩ := exists_slope hh hδ hg
  have hg0 : ContDiff ℝ ∞ fun s : ℝ => h (0, s) := hh.comp (contDiff_const.prodMk contDiff_id)
  have hgd : ∀ s, HasDerivAt (fun s : ℝ => h (0, s)) (fderiv ℝ h (0, s) (0, 1)) s := fun s =>
    (hh.differentiable (by simp) (0, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := m) (b := m + δ)).exists_bound_of_continuousOn
    (hg0.continuous.sub continuous_id).continuousOn
  set μ := rise m (m + δ) with hμ
  have hmδ : m < m + δ := lt_add_of_pos_right m hδ
  set φ : ℝ → ℝ := fun s => s + μ s * (m - s) with hφ
  set γ : ℝ → ℝ := fun s => h (0, s) + μ s * (s + (c + 1) - h (0, s)) with hγ
  set ρ := rise (m - 2 * δ) (m - δ) with hρ
  have hφs : ContDiff ℝ ∞ φ :=
    contDiff_id.add ((contDiff_rise _ _).mul (contDiff_const.sub contDiff_id))
  have hγs : ContDiff ℝ ∞ γ :=
    hg0.add ((contDiff_rise _ _).mul ((contDiff_id.add contDiff_const).sub hg0))
  have h1 : ∀ s ≤ m, φ s = s ∧ γ s = h (0, s) := fun s hs => by
    simp only [hφ, hγ, hμ, rise_of_le hmδ hs, zero_mul, add_zero, and_self]
  have h2 : ∀ s, m + δ ≤ s → φ s = m ∧ γ s = s + (c + 1) := fun s hs => by
    simp only [hφ, hγ, hμ, rise_of_ge hmδ hs, one_mul, add_sub_cancel, and_self]
  have h3 : ∀ s, m ≤ s → φ s ∈ Icc m (m + δ) := fun s hs => by
    rcases le_total (m + δ) s with h | h
    · rw [(h2 s h).1]
      exact ⟨le_rfl, hmδ.le⟩
    · have h4 := mul_nonneg (rise_nonneg m (m + δ) s) (sub_nonneg.2 hs)
      have h5 := mul_nonneg (sub_nonneg.2 (rise_le_one m (m + δ) s)) (sub_nonneg.2 hs)
      exact ⟨by simp only [hφ]; linarith, by simp only [hφ]; linarith⟩
  have hγd : ∀ s, m - 5 * δ < s → ∃ d, 0 < d ∧ HasDerivAt γ d s := fun s hs => by
    refine ⟨_, ?_, (hgd s).add ((((contDiff_rise _ _).differentiable (by simp) s).hasDerivAt).mul
      (((hasDerivAt_id s).add_const (c + 1)).sub (hgd s)))⟩
    rcases lt_or_ge (m + δ) s with h' | h'
    · have h4 : deriv (rise m (m + δ)) s = 0 := by
        refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
        filter_upwards [lt_mem_nhds h'] with r hr using rise_of_ge hmδ hr.le
      rw [h4, rise_of_ge hmδ h'.le]
      simp
    · have h4 := hg s ⟨hs, by linarith⟩
      have h5 : 0 ≤ deriv (rise m (m + δ)) s * (id s + (c + 1) - h (0, s)) := by
        rcases le_total m s with h6 | h6
        · have h7 := (abs_le.1 (hc s ⟨h6, h'⟩)).2
          refine mul_nonneg (deriv_rise_nonneg hmδ s) ?_
          simp only [Pi.sub_apply, id_eq] at h7 ⊢
          linarith
        · rcases h6.lt_or_eq with h6 | rfl
          · refine le_of_eq (Eq.symm (mul_eq_zero_of_left ?_ _))
            refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
            filter_upwards [gt_mem_nhds h6] with r hr using rise_of_le hmδ hr.le
          · have h7 := (abs_le.1 (hc s ⟨le_rfl, h'⟩)).2
            refine mul_nonneg (deriv_rise_nonneg hmδ s) ?_
            simp only [Pi.sub_apply, id_eq] at h7 ⊢
            linarith
      have h6 := rise_nonneg m (m + δ) s
      change 0 < fderiv ℝ h (0, s) (0, 1) + (deriv (rise m (m + δ)) s *
        (id s + (c + 1) - h (0, s)) +
        rise m (m + δ) s * (1 - fderiv ℝ h (0, s) (0, 1)))
      rcases (rise_le_one m (m + δ) s).lt_or_eq with h7 | h7
      · nlinarith [mul_pos (sub_pos.2 h7) h4]
      · rw [h7]
        linarith
  have hF₁ := contMDiff_shearTube hF hκ
  have hω : ContMDiff (modelQ n) (modelQ n) ∞ fun p : Euc n × ℝ => (p.1, φ p.2) :=
    contMDiff_fst.prodMk (contMDiff_iff_contDiff_prod.2 (hφs.comp contDiff_snd))
  have hD : ContMDiff (modelQ n) (modelQ n) ∞ (straightTube F κ φ γ ρ) := by
    refine (contMDiff_fst.comp (hF₁.comp hω)).prodMk (contMDiff_iff_contDiff_prod.2 ?_)
    exact (hγs.comp contDiff_snd).add ((contDiff_const.sub ((contDiff_rise _ _).comp
      contDiff_snd)).mul ((contDiff_height (hF₁.comp hω)).sub (hg0.comp (hφs.comp contDiff_snd))))
  have hρ1 : ∀ s, m ≤ s → ρ s = 1 := fun s hs => rise_of_ge (by linarith) (by linarith)
  have hρ0 : ∀ s ≤ m - 2 * δ, ρ s = 0 := fun s hs => rise_of_le (by linarith) hs
  refine ⟨κ, φ, γ, ρ, c + 1, C, hF₁.continuous, hD, fun s => ?_, hC0, fun s v => ?_, hκ0,
    fun s => ⟨rise_nonneg _ _ _, rise_le_one _ _ _⟩, hρ0, hρ1, h1, h3, h2, ?_⟩
  · have hj : Function.Injective (mfderiv (modelQ n) (modelQ n)
      (straightTube F κ φ γ ρ) (0, s)) := by
      rcases lt_or_ge s (m - 2 * δ) with hs | hs
      · have h4 : straightTube F κ φ γ ρ =ᶠ[𝓝 (0, s)] shearTube F κ := by
          filter_upwards [(continuous_snd.tendsto ((0 : Euc n), s)).eventually (gt_mem_nhds hs)]
            with p hp
          have h5 := h1 p.2 (by linarith)
          refine Prod.ext ?_ ?_
          · simp only [straightTube, h5.1, Prod.mk.eta]
          · simp only [straightTube, h5.1, h5.2, hρ0 p.2 hp.le, Prod.mk.eta]
            ring
        rw [h4.mfderiv_eq]
        refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
        have h5 := (mfderiv_shearTube hF hκ s w.1 w.2).symm.trans hw
        have h6 := hi s (h5.trans (map_zero _).symm)
        have h7 : w.1 = 0 := congrArg (fun p : Euc n × ℝ => p.1) h6
        have h8 : w.2 - _ = 0 := congrArg (fun p : Euc n × ℝ => p.2) h6
        rw [h7, Prod.mk_zero_zero, map_zero, mul_zero, sub_zero] at h8
        exact Prod.ext h7 h8
      · obtain ⟨d, hd, hd'⟩ := hγd s (by linarith)
        refine injective_mfderiv_straightTube hF hκ (hi _) (hκ1 _ ?_)
          (hφs.differentiable (by simp) s).hasDerivAt hd'
          ((contDiff_rise _ _).differentiable (by simp) s).hasDerivAt hd
        rcases le_total s m with h4 | h4
        · rw [(h1 s h4).1]
          exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith [(h3 s h4).1], (h3 s h4).2⟩
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hD.contMDiffOn isOpen_univ
      (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) hj rfl
  · exact (ContinuousLinearMap.le_opNorm (κ s • axisSlope h s) v).trans
      (mul_le_mul_of_nonneg_right (hC s) (norm_nonneg v))
  · refine strictMonoOn_of_hasDerivAt_pos hγs.continuous (convex_Ici m) fun s hs => ?_
    rw [interior_Ici] at hs
    exact hγd s (by linarith [mem_Ioi.1 hs])

end TopComb
