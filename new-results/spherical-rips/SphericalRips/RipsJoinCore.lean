import SphericalRips.RipsJoinMaps

/-!
# The join is a homotopy retract of the thickening just above the simplex scale

With the notation of `RipsJoinMaps`: `Γ ∘ Φ ≃ id_J` (`gamma_comp_phi_homotopic`) and
`i ∘ Φ ∘ Γ ≃ i` for the inclusion `i : VR^m_<(S^m; b) → VR^m_<(S^m; c)`
(`incl_comp_homotopic`), provided `b + η ≤ c` where `η` is the precision of the recovery.
`exists_plateau_sandwich` chooses all parameters: for every `c > ζ_m` there is `b ∈ (ζ_m, c)`
with maps `f : J → VR^m_<(S^m; b)` and `g : VR^m_<(S^m; b) → J` satisfying both relations.
-/

noncomputable section

open Set Topology Filter Metric Real unitInterval TopComb TopComb.CriticalSphere
open TopComb.AlexandrovSpaces TopComb.Rips.Plateau ContinuousMap TopComb.Discontinuity TopComb.Rips
open scoped RealInnerProductSpace

namespace SphericalRips.JoinPlateau

variable {m : ℕ}

local notation "ρ₀" => criticalDiskRadius (SphereAmbient m)

attribute [local irreducible] simplexSide joinLaw sphereMean

/-! ### The radial data of `Γ ∘ Φ` -/

/-- The direction vector of the mean of the law of `Φ`, extended continuously through `t = 0`. -/
def wv (p : Sph m × SimplexSpace m × I) : SphereAmbient m :=
  if (p.2.2 : ℝ) ≤ 1 / 2 then sphereMean (simplexSide (finrank_pos' m) p.1 p.2.1)
  else sphereMean (jl p)

theorem inner_wv (p : Sph m × SimplexSpace m × I) : ρ₀ ≤ ⟪(p.1 : SphereAmbient m), wv p⟫ := by
  unfold wv
  split_ifs with h
  · exact inner_sphereMean_simplexSide p.1 p.2.1
  · exact inner_sphereMean_jl_of_ge (le_of_lt (not_le.1 h))

theorem wv_ne_zero (p : Sph m × SimplexSpace m × I) : wv p ≠ 0 := by
  intro h
  have := inner_wv p
  rw [h, inner_zero_right] at this
  exact (criticalDiskRadius_pos (finrank_pos' m)).not_ge this

theorem continuous_wv : Continuous (wv (m := m)) := by
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd.snd) continuous_const
    fun p hp => ?_
  · exact continuous_sphereMean.comp ((continuous_simplexSide _).comp
      (continuous_fst.prodMk continuous_snd.fst))
  · exact continuous_sphereMean.comp (continuous_joinLaw _)
  · rw [sphereMean_jl_of_le hp.le, hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right,
      Subtype.coe_mk, one_smul]

attribute [local irreducible] wv

/-- The direction `ŷ(x, P, t)` of the mean of `Φ[x, P, t]`. -/
def yhat (p : Sph m × SimplexSpace m × I) : Sph m := AngSphere.normalize (wv p) (wv_ne_zero p)

theorem continuous_yhat : Continuous (yhat (m := m)) := by
  have h := AngSphere.continuous_normalize.comp (continuous_wv.subtype_mk (wv_ne_zero (m := m)))
  simp only [Function.comp_def] at h
  exact h

attribute [local irreducible] yhat

theorem inner_yhat_pos (p : Sph m × SimplexSpace m × I) :
    0 < ⟪(p.1 : SphereAmbient m), (yhat p : SphereAmbient m)⟫ := by
  rw [yhat, AngSphere.coe_normalize, inner_smul_right]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 (wv_ne_zero p)))
    ((criticalDiskRadius_pos (finrank_pos' m)).trans_le (inner_wv p))

/-- The join parameter `min(‖mean Φ[x, P, t]‖/δ, 1)`. -/
def lam (δ : ℝ) (p : Sph m × SimplexSpace m × I) : I :=
  projIcc 0 1 zero_le_one ‖δ⁻¹ • sphereMean (jl p)‖

theorem continuous_mean_jl : Continuous fun p : Sph m × SimplexSpace m × I => sphereMean (jl p) :=
  continuous_sphereMean.comp (continuous_joinLaw _)

theorem continuous_lam (δ : ℝ) : Continuous (lam (m := m) δ) :=
  continuous_projIcc.comp ((continuous_mean_jl.const_smul δ⁻¹).norm)

attribute [local irreducible] lam

theorem normalize_eq_of_eq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) {a : ℝ} (ha : 0 < a) (h : v = a • w) :
    AngSphere.normalize v hv = AngSphere.normalize w hw := by
  subst h
  exact QuotientJoin.normalize_smul ha hw hv

/-- `Γ(Φ[x, P, t]) = [ŷ, R(Φ[x, P, t]), λ]`. -/
theorem gammaFun_jl (R : FiniteProbability (Sph m) → SimplexSpace m) {δ : ℝ} (hδ : 0 < δ)
    (p : Sph m × SimplexSpace m × I) :
    gammaFun R δ (jl p) = QuotientJoin.mk (yhat p, R (jl p), lam δ p) := by
  by_cases h0 : sphereMean (jl p) = 0
  · have hl : lam δ p = 0 := by
      rw [lam, h0, smul_zero, norm_zero]
      exact projIcc_left _
    rw [gammaFun, h0, smul_zero, QuotientJoin.radial_zero _ (yhat p), hl]
  · have hv : δ⁻¹ • sphereMean (jl p) ≠ 0 := smul_ne_zero (inv_ne_zero hδ.ne') h0
    have hl : projIcc 0 1 zero_le_one ‖δ⁻¹ • sphereMean (jl p)‖ = lam δ p := by rw [lam]
    rw [gammaFun, QuotientJoin.radial_of_ne_zero _ hv, hl]
    congr 2
    rw [normalize_eq_of_eq_smul hv h0 (inv_pos.2 hδ) rfl]
    unfold yhat
    by_cases ht : (p.2.2 : ℝ) ≤ 1 / 2
    · have hm := sphereMean_jl_of_le ht
      set a : ℝ := (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ)) : ℝ)
      have ha0 : 0 ≤ a := (projIcc 0 1 zero_le_one _).2.1
      have ha : 0 < a := lt_of_le_of_ne ha0 fun h => h0 (by rw [hm, ← h, zero_smul])
      have hw : wv p = sphereMean (simplexSide (finrank_pos' m) p.1 p.2.1) := by
        rw [wv, ite_eq_left_of_eq_true _ _ (eq_true ht)]
      refine normalize_eq_of_eq_smul h0 (wv_ne_zero p) ha ?_
      rw [hm, hw]
    · have hw : wv p = sphereMean (jl p) := by
        rw [wv, ite_eq_right_of_eq_false _ _ (eq_false ht)]
      exact normalize_eq_of_eq_smul h0 (wv_ne_zero p) one_pos (by rw [hw, one_smul])

/-! ### `Γ ∘ Φ ≃ id` -/

section GammaPhi

variable {R : FiniteProbability (Sph m) → SimplexSpace m} {ε η δ b : ℝ}

/-- The law of the path of simplices from `R(Φ[x, P, t])` to `P`. -/
def pathLaw (q : (Sph m × SimplexSpace m × I) × I) : FiniteProbability (Sph m) :=
  FiniteProbability.mix q.2 (jl q.1) q.1.2.1.1.1

/-- The first homotopy: move the simplex coordinate. -/
def H1 (R : FiniteProbability (Sph m) → SimplexSpace m) (δ : ℝ)
    (q : (Sph m × SimplexSpace m × I) × I) : SimplexJoin m :=
  QuotientJoin.mk (yhat q.1, R (pathLaw q), lam δ q.1)

theorem combo_ne_zero (p : Sph m × SimplexSpace m × I) (u : I) :
    (1 - (u : ℝ)) • (yhat p : SphereAmbient m) + (u : ℝ) • (p.1 : SphereAmbient m) ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => ⟪(p.1 : SphereAmbient m), v⟫) h
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, AngSphere.coe_norm,
    one_pow, mul_one, inner_zero_right] at h1
  have hy := inner_yhat_pos p
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  rcases eq_or_lt_of_le hu1 with h' | h'
  · rw [h'] at h1; linarith
  · nlinarith

/-- The second homotopy: the radial straight line to the identity. -/
def H2 (δ : ℝ) (q : (Sph m × SimplexSpace m × I) × I) : SimplexJoin m :=
  QuotientJoin.mk (AngSphere.normalize _ (combo_ne_zero q.1 q.2), q.1.2.1,
    projIcc 0 1 zero_le_one ((1 - (q.2 : ℝ)) * (lam δ q.1 : ℝ) + (q.2 : ℝ) * (q.1.2.2 : ℝ)))

theorem continuous_H2 (δ : ℝ) : Continuous (H2 (m := m) δ) := by
  have hu : Continuous fun q : (Sph m × SimplexSpace m × I) × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hy : Continuous fun q : (Sph m × SimplexSpace m × I) × I =>
      (yhat q.1 : SphereAmbient m) := by
    have h := AngSphere.continuous_coe.comp (continuous_yhat.comp
      (continuous_fst : Continuous fun q : (Sph m × SimplexSpace m × I) × I => q.1))
    simp only [Function.comp_def] at h
    exact h
  have hx : Continuous fun q : (Sph m × SimplexSpace m × I) × I => (q.1.1 : SphereAmbient m) :=
    AngSphere.continuous_coe.comp continuous_fst.fst
  have hl : Continuous fun q : (Sph m × SimplexSpace m × I) × I => (lam δ q.1 : ℝ) := by
    have h := continuous_subtype_val.comp ((continuous_lam (m := m) δ).comp
      (continuous_fst : Continuous fun q : (Sph m × SimplexSpace m × I) × I => q.1))
    simp only [Function.comp_def] at h
    exact h
  have ht : Continuous fun q : (Sph m × SimplexSpace m × I) × I => (q.1.2.2 : ℝ) :=
    continuous_subtype_val.comp continuous_fst.snd.snd
  have hv : Continuous fun q : (Sph m × SimplexSpace m × I) × I =>
      (1 - (q.2 : ℝ)) • (yhat q.1 : SphereAmbient m) + (q.2 : ℝ) • (q.1.1 : SphereAmbient m) :=
    (((continuous_const (y := (1 : ℝ))).sub hu).smul hy).add (hu.smul hx)
  have hn : Continuous fun q : (Sph m × SimplexSpace m × I) × I =>
      AngSphere.normalize _ (combo_ne_zero q.1 q.2) := by
    have h := AngSphere.continuous_normalize.comp (hv.subtype_mk fun q => combo_ne_zero q.1 q.2)
    simp only [Function.comp_def] at h
    exact h
  have hP : Continuous fun q : (Sph m × SimplexSpace m × I) × I => q.1.2.1 :=
    continuous_fst.snd.fst
  have hp : Continuous fun q : (Sph m × SimplexSpace m × I) × I =>
      projIcc (0 : ℝ) 1 zero_le_one
        ((1 - (q.2 : ℝ)) * (lam δ q.1 : ℝ) + (q.2 : ℝ) * (q.1.2.2 : ℝ)) := by
    have h := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one).comp
      ((((continuous_const (y := (1 : ℝ))).sub hu).mul hl).add (hu.mul ht))
    simp only [Function.comp_def] at h
    exact h
  have h := QuotientJoin.continuous_mk.comp (hn.prodMk (hP.prodMk hp))
  simp only [Function.comp_def] at h
  exact h

theorem jl_zero (x : Sph m) (P : SimplexSpace m) : jl (x, P, 0) = P.1.1 := joinLaw_zero _ x P

theorem jl_one (x : Sph m) (P : SimplexSpace m) : jl (x, P, 1) = FiniteProbability.dirac x :=
  joinLaw_one _ x P

theorem lam_zero (δ : ℝ) (x : Sph m) (P : SimplexSpace m) : lam δ (x, P, 0) = 0 := by
  have h0 : sphereMean P.1.1 = 0 := P.2
  rw [lam, jl_zero, h0, smul_zero, norm_zero]
  exact projIcc_left _

theorem lam_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : Sph m) (P : SimplexSpace m) :
    lam δ (x, P, 1) = 1 := by
  rw [lam, jl_one, sphereMean_dirac, norm_smul, AngSphere.coe_norm, mul_one,
    Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
  exact projIcc_of_right_le _ (one_le_inv_iff₀.2 ⟨hδ, hδ1⟩)

theorem yhat_one (x : Sph m) (P : SimplexSpace m) : yhat (x, P, 1) = x := by
  have hw : wv (x, P, 1) = (x : SphereAmbient m) := by
    have h2 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [wv, ite_eq_right_of_eq_false _ _ (eq_false h2), jl_one, sphereMean_dirac]
  apply AngSphere.ext
  rw [yhat, AngSphere.coe_normalize, hw, AngSphere.coe_norm, inv_one, one_smul]

/-- Compatibility with the identifications of the join, from the two ends. -/
theorem join_compat {W : Type*} {H : (Sph m × SimplexSpace m × I) × I → W}
    (h0 : ∀ x x' P u, H ((x, P, 0), u) = H ((x', P, 0), u))
    (h1 : ∀ x P P' u, H ((x, P, 1), u) = H ((x, P', 1), u)) :
    ∀ p p' u, QuotientJoin.mk p = QuotientJoin.mk p' → H (p, u) = H (p', u) := by
  rintro ⟨x, P, t⟩ ⟨x', P', t'⟩ u h
  rcases QuotientJoin.mk_eq_mk_iff.1 h with h | ⟨ht, ht', hP⟩ | ⟨ht, ht', hx⟩
  · rw [h]
  · obtain rfl : t = 0 := ht
    obtain rfl : t' = 0 := ht'
    obtain rfl : P = P' := hP
    exact h0 x x' P u
  · obtain rfl : t = 1 := ht
    obtain rfl : t' = 1 := ht'
    obtain rfl : x = x' := hx
    exact h1 x P P' u

theorem H2_compat {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ p p' u, QuotientJoin.mk p = QuotientJoin.mk p' → H2 (m := m) δ (p, u) = H2 δ (p', u) := by
  refine join_compat (fun x x' P u => ?_) (fun x P P' u => ?_)
  · simp only [H2, lam_zero]
    exact QuotientJoin.mk_eq_of_eq_zero (by simp)
  · simp only [H2, lam_one hδ hδ1, yhat_one]
    exact QuotientJoin.mk_eq_of_eq_one (by simp)

/-- The middle map `[x, P, t] ↦ [ŷ, P, λ]`. -/
def G1 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : C(SimplexJoin m, SimplexJoin m) :=
  QuotientJoin.lift ⟨fun p => H2 δ (p, 0), (continuous_H2 δ).comp
    (continuous_id.prodMk continuous_const)⟩ fun p p' h => H2_compat hδ hδ1 p p' 0 h

theorem G1_homotopic_id {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (G1 (m := m) hδ hδ1).Homotopic (ContinuousMap.id _) := by
  refine homotopic_of_join _ _ (H2 δ) (continuous_H2 δ) (H2_compat hδ hδ1) (fun p => rfl)
    fun p => ?_
  obtain ⟨x, P, t⟩ := p
  simp only [H2]
  congr 1
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · apply AngSphere.ext
    simp
  · simp [projIcc_val]

theorem norm_mean_ge_of_ge (hδρ : 2 * δ ≤ criticalDiskRadius (SphereAmbient m))
    {p : Sph m × SimplexSpace m × I} (h : 1 / 2 ≤ (p.2.2 : ℝ)) :
    2 * δ ≤ ‖sphereMean (jl p)‖ := by
  have h1 := inner_sphereMean_jl_of_ge h
  have h2 := real_inner_le_norm (p.1 : SphereAmbient m) (sphereMean (jl p))
  rw [AngSphere.coe_norm, one_mul] at h2
  linarith

theorem H1_compat (hδ : 0 < δ) (hδρ : 2 * δ ≤ criticalDiskRadius (SphereAmbient m)) :
    ∀ p p' u, QuotientJoin.mk p = QuotientJoin.mk p' →
    H1 (m := m) R δ (p, u) = H1 R δ (p', u) := by
  have hδ1 : δ ≤ 1 := by linarith [criticalDiskRadius_le_one m]
  refine join_compat (fun x x' P u => ?_) (fun x P P' u => ?_)
  · simp only [H1, pathLaw, jl_zero, lam_zero]
    exact QuotientJoin.mk_eq_of_eq_zero rfl
  · simp only [H1, yhat_one, lam_one hδ hδ1]
    exact QuotientJoin.mk_eq_of_eq_one rfl

theorem continuous_H1 (hR : GoodRecovery m R ε η) (hδ : 0 < δ) (hδε : 2 * δ ≤ ε)
    (hδρ : 2 * δ ≤ criticalDiskRadius (SphereAmbient m)) : Continuous (H1 (m := m) R δ) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hlam := continuous_lam (m := m) δ
  rcases lt_or_ge ‖sphereMean (jl q.1)‖ (2 * δ) with h | h
  · have ht : (q.1.2.2 : ℝ) ≤ 1 / 2 := by
      by_contra ht
      exact (norm_mean_ge_of_ge hδρ (le_of_lt (not_le.1 ht))).not_gt h
    have hpc : Continuous (pathLaw (m := m)) := by
      have hP : Continuous fun q : (Sph m × SimplexSpace m × I) × I => q.1.2.1.1.1 :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst.snd.fst)
      have hj : Continuous fun q : (Sph m × SimplexSpace m × I) × I => jl q.1 :=
        (continuous_joinLaw (finrank_pos' m)).comp continuous_fst
      have h := FiniteProbability.continuous_mix.comp (continuous_snd.prodMk (hj.prodMk hP))
      simp only [Function.comp_def] at h
      exact h
    have hd : DiamLE (pathLaw q) (simplexAngle m + ε) := by
      intro x hx y hy
      have hs : ∀ z ∈ (pathLaw q).weights.support, z ∈ q.1.2.1.1.1.weights.support :=
        fun z hz => (mem_support_mix hz).elim (support_jl_of_le ht z) id
      exact (dist_le_of_simplex _ (hs x hx) (hs y hy)).trans (by linarith)
    have hn : ‖sphereMean (pathLaw q)‖ ≤ ε := by
      rw [pathLaw, sphereMean_mix, show sphereMean q.1.2.1.1.1 = 0 from q.1.2.1.2, smul_zero,
        add_zero, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 q.2.2.2)]
      have : 1 - (q.2 : ℝ) ≤ 1 := by linarith [q.2.2.1]
      nlinarith [norm_nonneg (sphereMean (jl q.1))]
    have hy : Continuous fun q : (Sph m × SimplexSpace m × I) × I => yhat q.1 :=
      continuous_yhat.comp continuous_fst
    have hl : Continuous fun q : (Sph m × SimplexSpace m × I) × I => lam δ q.1 :=
      hlam.comp continuous_fst
    have hRc : ContinuousAt (fun q : (Sph m × SimplexSpace m × I) × I => R (pathLaw q)) q :=
      (hR.cont _ hd hn).comp hpc.continuousAt
    have h := QuotientJoin.continuous_mk.continuousAt.comp
      (hy.continuousAt.prodMk (hRc.prodMk hl.continuousAt))
    simp only [Function.comp_def] at h
    exact h
  · have hev : ∀ᶠ q' in 𝓝 q, δ < ‖sphereMean (jl q'.1)‖ :=
      ((continuous_mean_jl.comp continuous_fst).norm.continuousAt).eventually
        (lt_mem_nhds (by simp only [Function.comp_apply]; linarith))
    have hc : Continuous fun q' : (Sph m × SimplexSpace m × I) × I =>
        (QuotientJoin.mk (yhat q'.1, referenceUniformLaw m, (1 : I)) : SimplexJoin m) := by
      have hy : Continuous fun q' : (Sph m × SimplexSpace m × I) × I => yhat q'.1 :=
        continuous_yhat.comp continuous_fst
      have hk : Continuous fun _ : (Sph m × SimplexSpace m × I) × I =>
          ((referenceUniformLaw m : SimplexSpace m), (1 : I)) := continuous_const
      have h := QuotientJoin.continuous_mk.comp (hy.prodMk hk)
      simp only [Function.comp_def] at h
      exact h
    refine hc.continuousAt.congr ?_
    filter_upwards [hev] with q' hq'
    have hl : lam δ q'.1 = 1 := by
      rw [lam, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
      refine projIcc_of_right_le _ ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hδ, one_mul]; exact hq'.le
    unfold H1
    rw [hl]
    exact QuotientJoin.mk_one _ _ _

/-- **`Γ ∘ Φ ≃ id_J`.** -/
theorem gamma_comp_phi_homotopic (hR : GoodRecovery m R ε η) (hδ : 0 < δ) (hδε' : 2 * δ ≤ ε)
    (hδρ' : 2 * δ ≤ criticalDiskRadius (SphereAmbient m)) (hb : 0 < b)
    (hbε : b ≤ simplexAngle m + ε) (hζb : simplexAngle m < b) :
    ((gammaMap hR hδ hδε' hb hbε).comp (phiMap hb hζb)).Homotopic (ContinuousMap.id _) := by
  have hδ1 : δ ≤ 1 := by linarith [criticalDiskRadius_le_one m]
  refine Homotopic.trans ?_ (G1_homotopic_id hδ hδ1)
  refine homotopic_of_join _ _ (H1 R δ) (continuous_H1 hR hδ hδε' hδρ')
    (H1_compat hδ hδρ') (fun p => ?_) fun p => ?_
  · change _ = gammaFun R δ (jl p)
    rw [gammaFun_jl R hδ p, H1, pathLaw, FiniteProbability.mix_zero]
  · change H1 R δ (p, 1) = H2 δ (p, 0)
    unfold H1 H2 pathLaw
    rw [FiniteProbability.mix_one, hR.fix]
    congr 1
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · apply AngSphere.ext; simp
    · simp [projIcc_val]

end GammaPhi

end SphericalRips.JoinPlateau
